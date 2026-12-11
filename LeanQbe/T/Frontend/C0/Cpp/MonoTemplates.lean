/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
public import LeanQbe.T.Frontend.C0.Cpp.TemplateMangle
public import LeanQbe.T.Frontend.C0.Cpp.TemplateSubst
public import LeanQbe.T.Frontend.C0.Cpp.TemplateDeduce
public import LeanQbe.T.Frontend.C0.Cpp.MonoState
public import LeanQbe.T.Frontend.C0.Cpp.MonoPhase1
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Pass 0.6 Worklist Template Monomorphizer (`MonoTemplates`)

Pure (non-`meta`), deterministic, cycle-safe AST monomorphizer executing right after
`Cxx17Sugar.desugarAnonNamespaces` and before `flattenNestedClassTypes`,
`expandSingleInheritance`, `Mangle`, `BoringContainers`, `ClassRaii`, `MoveSem`,
`OverloadStd`, `StdTypes`, and `ConstRef`:
* Captures definition-site namespace & `using` scopes for every class, function, and
  alias template (preventing instantiation-site namespace capture).
* Supports explicit & partial class template specialization with skolemized partial
  ordering and fail-closed ambiguity rejection, plus explicit function template
  specializations.
* Supports variadic template parameter packs (`typename... Ts`, `size_t... Ns`),
  function parameter packs (`Ts... args`), `sizeof...(Ts)`, pack expansions (`args...`),
  and ISO C++17 unary/binary/comma fold expressions.
* Lazily instantiates regular class-template methods on demand (and eagerly on
  `template struct Foo<...>;`), plus evaluates intrinsic C++17 type traits
  (`std::is_same_v`, `cpp0::is_pointer_v`, `is_const_v`, etc.).
* Performs immediate instantiation-time `if constexpr` dead-branch pruning BEFORE
  scanning instantiated bodies for nested instantiations.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Phase 2: Normalization, Specialization Selection, Lazy Methods & Worklist -/

mutual
  /-- Evaluate an intrinsic C++17 type trait (`std::is_same_v`, `cpp0::is_pointer_v`,
  `is_same<A, B>::value`, etc.) if `path`/`tail` names one. -/
  private partial def tryEvalBuiltinTypeTrait (curNs : List String) (usings : ScopeUsings)
      (path : List String) (targs : List TemplateArg) (tail : List String) :
      MonoM (Option CppExpr) := do
    let some traitName := matchBuiltinTypeTraitPath path tail
      | return none
    let mut normTys : List QualType := []
    for ta in targs do
      match ta with
      | .typeArg ty =>
        let nty ← normalizeQualType curNs usings ty true
        normTys := normTys ++ [nty]
      | _ =>
        throw s!"type trait '{traitName}' expects type arguments only"
    let st ← get
    let b ← MonadExcept.ofExcept (evalBuiltinTypeTrait st.constEnv traitName normTys)
    pure (some (.boolLit b))

  /-- Evaluate a compile-time constant expression in Pass 0.6, first resolving any nested
  template applications in `sizeof`/`alignof`/`offsetof`, type traits, and `Tmpl<...>::CONST`. -/
  private partial def evalMonoConstTyped (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (e : CppExpr) : MonoM ConstInt := do
    let e' ← prepareConstExpr curNs usings pScope e
    let st ← get
    let sc := pScope.toConstEvalScope st curNs usings
    MonadExcept.ofExcept (evalConstTypedWithScopeTypedLocals sc curNs pScope.constLocs 2048 e')

  private partial def evalMonoConstInt (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (e : CppExpr) : MonoM Int := do
    pure (← evalMonoConstTyped curNs usings pScope e).val

  private partial def prepareConstExpr (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope := {}) (e : CppExpr) : MonoM CppExpr := do
    let cMini := pScope.toMiniEnv
    match e with
    | .sizeofPack nm =>
      throw s!"'sizeof...({nm})' is only valid inside a variadic template"
    | .packExpand _ =>
      throw "parameter pack expansion '...' is only valid inside a variadic template"
    | .foldExpr _ _ _ _ =>
      throw "fold expression is only valid inside a variadic template"
    | .templateQualVar path isG targs tail =>
      if let some bExpr ← tryEvalBuiltinTypeTrait curNs usings path targs tail then
        return bExpr
      let (instPath, instIsG) ← resolveTemplateClassApp curNs usings path isG targs
      pure (.qualVar (instPath ++ tail) instIsG)
    | .templateCall path isG targs tail args =>
      monoExpr curNs usings cMini (.templateCall path isG targs tail args)
    | .sizeofExpr (.var nm) =>
      if isUnshadowedTypePathInMono (← get) curNs usings pScope [nm] false then
        return .sizeofTy (← normalizeQualType curNs usings (QualType.plain (.named [nm] false))
          true maxAliasDepth pScope)
      pure (.sizeofExpr (.var nm))
    | .sizeofExpr (.qualVar p isG) =>
      if isUnshadowedTypePathInMono (← get) curNs usings pScope p isG then
        return .sizeofTy (← normalizeQualType curNs usings (QualType.plain (.named p isG))
          true maxAliasDepth pScope)
      pure (.sizeofExpr (.qualVar p isG))
    | .call fnPath isG args =>
      let args' ← args.mapM (prepareConstExpr curNs usings pScope)
      let st ← get
      if fnPath.length >= 2 then
        let clsPath := fnPath.dropLast
        let mNm := fnPath.getLast!
        let clsCanon? :=
          (resolveClassNameCanon? st curNs usings (QualType.plain (.named clsPath isG))).orElse
            fun () =>
              if !isG && clsPath.length == 1 && st.lazyClassMethods.contains clsPath.head! then
                some clsPath.head!
              else none
        if let some cc := clsCanon? then
          ensureLazyClassMethod cc mNm
      let st1 ← get
      if let some fnCanon := lookupInNsTable st1.nsFnTmpls curNs usings fnPath isG then
        let argTys := args'.map (inferMiniExprTy st1 curNs usings cMini)
        let argLVals := args'.map (exprIsLValMini st1 curNs usings cMini)
        if let some (fp, fg) ← tryResolveFnOrConcrete curNs usings fnPath isG fnCanon
            argTys argLVals then
          return .call fp fg args'
      pure (.call fnPath isG args')
    | other =>
      AstMap.mapExprTypesAndChildrenM
        (fun ty => normalizeQualType curNs usings ty true maxAliasDepth pScope)
        (prepareConstExpr curNs usings pScope) other

  /-- Resolve a class or alias template application `path<targs>` to `(path, isG)`. -/
  private partial def resolveTemplateClassApp (curNs : List String) (usings : ScopeUsings)
      (path : List String) (isG : Bool) (targs : List TemplateArg) :
      MonoM (List String × Bool) := do
    let qt ← normalizeQualType curNs usings
      (QualType.plain (.templateApp path isG targs [])) true
    match qt.ty with
    | .structTag p g | .unionTag p g | .named p g => pure (p, g)
    | other =>
      throw (s!"template '{String.intercalate "::" path}' did not resolve to a class type " ++
        s!"(got {repr other})")

  /-- Normalize raw template arguments against `tparams` (supporting trailing variadic packs
  and sequential default arguments). -/
  private partial def normalizeTemplateArgs (label : String) (tmplNs : List String)
      (tmplUsings : ScopeUsings) (callNs : List String) (callUsings : ScopeUsings)
      (tparams : List TemplateParam) (rawArgs : List TemplateArg) :
      MonoM (List CanonTemplateArg) := do
    let hasPack := hasAnyPackParam tparams
    if !hasPack && rawArgs.length > tparams.length then
      throw s!"too many template arguments for '{label}' ({rawArgs.length} > {tparams.length})"
    let mut canonArgs : List CanonTemplateArg := []
    let stInit ← get
    let mut env : SubstEnv := { constEnv := stInit.constEnv }
    let mut remRaw := rawArgs
    for tp in tparams do
      match tp with
      | .typeParam nm defTy? =>
        match remRaw with
        | .typeArg ty :: rest =>
          remRaw := rest
          let nty ← normalizeQualType callNs callUsings ty true
          canonArgs := canonArgs ++ [.typeArg nty]
          env := { env with typeMap := env.typeMap.insert nm nty }
        | .exprArg _ :: _ =>
          throw s!"template parameter '{nm}' of '{label}' expects a type, got an expression"
        | .packExpandType _ :: _ | .packExpandExpr _ :: _ =>
          throw s!"unexpanded pack argument '...' in instantiation of '{label}'"
        | [] =>
          match defTy? with
          | some defTyRaw =>
            env := { env with constEnv := (← get).constEnv }
            let defSub ← MonadExcept.ofExcept (substQualType env defTyRaw)
            let defNorm ← normalizeQualType tmplNs tmplUsings defSub true
            canonArgs := canonArgs ++ [.typeArg defNorm]
            env := { env with typeMap := env.typeMap.insert nm defNorm }
          | none =>
            throw s!"too few template arguments for '{label}' (missing '{nm}')"
      | .nonTypeParam ptyRaw nm defVal? =>
        env := { env with constEnv := (← get).constEnv }
        let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
        let pty ← normalizeQualType tmplNs tmplUsings ptySub true
        let st ← get
        if !isValidNttpType st.constEnv pty then
          throw s!"non-type template parameter '{nm}' must have integral, bool, or enum type"
        match remRaw with
        | .exprArg e :: rest =>
          remRaw := rest
          let rawV ← evalMonoConstInt callNs callUsings {} e
          let st2 ← get
          let sc2 := st2.toConstEvalScope tmplNs tmplUsings
          let normV := normalizeConstForTyCore sc2.resolveAlias sc2.lookupEnumBase pty rawV
            (some (sc2.lookupEnumBaseAt none))
          canonArgs := canonArgs ++ [.valArg pty normV]
          env := { env with valMap := env.valMap.insert nm (pty, normV), constEnv := st2.constEnv }
        | .typeArg _ :: _ =>
          throw s!"non-type template parameter '{nm}' of '{label}' expects a value, got a type"
        | .packExpandType _ :: _ | .packExpandExpr _ :: _ =>
          throw s!"unexpanded pack argument '...' in instantiation of '{label}'"
        | [] =>
          match defVal? with
          | some defERaw =>
            env := { env with constEnv := (← get).constEnv }
            let defESub ← MonadExcept.ofExcept (substExpr env defERaw)
            let rawV ← evalMonoConstInt tmplNs tmplUsings {} defESub
            let st2 ← get
            let sc2 := st2.toConstEvalScope tmplNs tmplUsings
            let normV := normalizeConstForTyCore sc2.resolveAlias sc2.lookupEnumBase pty rawV
              (some (sc2.lookupEnumBaseAt none))
            canonArgs := canonArgs ++ [.valArg pty normV]
            env := {
              env with
              valMap := env.valMap.insert nm (pty, normV)
              constEnv := st2.constEnv
            }
          | none =>
            throw s!"too few template arguments for '{label}' (missing '{nm}')"
      | .typePackParam nm =>
        let mut packTys : List QualType := []
        for rawArg in remRaw do
          match rawArg with
          | .typeArg ty =>
            let nty ← normalizeQualType callNs callUsings ty true
            packTys := packTys ++ [nty]
            canonArgs := canonArgs ++ [.typeArg nty]
          | .exprArg _ =>
            throw s!"type parameter pack '{nm}' of '{label}' expects types, got an expression"
          | .packExpandType _ | .packExpandExpr _ =>
            throw s!"unexpanded pack argument '...' in instantiation of '{label}'"
        env := { env with typePackMap := env.typePackMap.insert nm packTys }
        remRaw := []
      | .nonTypePackParam ptyRaw nm =>
        env := { env with constEnv := (← get).constEnv }
        let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
        let pty ← normalizeQualType tmplNs tmplUsings ptySub true
        let st ← get
        if !isValidNttpType st.constEnv pty then
          throw s!"non-type parameter pack '{nm}' must have integral, bool, or enum type"
        let mut packVs : List Int := []
        for rawArg in remRaw do
          match rawArg with
          | .exprArg e =>
            let rawV ← evalMonoConstInt callNs callUsings {} e
            let st2 ← get
            let sc2 := st2.toConstEvalScope tmplNs tmplUsings
            let normV := normalizeConstForTyCore sc2.resolveAlias sc2.lookupEnumBase pty rawV
              (some (sc2.lookupEnumBaseAt none))
            packVs := packVs ++ [normV]
            canonArgs := canonArgs ++ [.valArg pty normV]
          | .typeArg _ =>
            throw s!"non-type parameter pack '{nm}' of '{label}' expects values, got a type"
          | .packExpandType _ | .packExpandExpr _ =>
            throw s!"unexpanded pack argument '...' in instantiation of '{label}'"
        env := { env with valPackMap := env.valPackMap.insert nm (pty, packVs) }
        remRaw := []
    if !remRaw.isEmpty then
      throw s!"too many template arguments for '{label}'"
    pure canonArgs

  /-- Resolve a member type chain `tail` (`::value_type`, `::Node::val_t`, inherited aliases,
  nested classes/enums) starting from concrete/instantiated class `baseClsCanon`. -/
  private partial def resolveMemberTypeChain (baseClsCanon : String) (tail : List String)
      (outerConst : Bool) (expandAliases : Bool) (aliasFuel : Nat) :
      MonoM (Option QualType) := do
    if aliasFuel == 0 then
      let tStr := String.intercalate "::" tail
      throw s!"cyclic member type alias while resolving '{baseClsCanon}::{tStr}'"
    let seg :: more := tail | return none
    let st ← get
    let rec findInHierarchy (cc : String) (hf : Nat) : MonoM (Option QualType) := do
      if hf == 0 then return none
      let some cd := lookupClassDeclAny? st cc | return none
      let cNs := st.concreteClassNs.getD cc []
      let cU := st.classDefUsings.getD cc (activeUsingsAt st cNs)
      let aliasHit? := (cd.typeAliases.find? (·.1 == seg)).map (·.2) |>.orElse fun () =>
        cd.nestedDecls.findSome? fun
          | .typedefDecl anm aty => if anm == seg then some aty else none
          | _ => none
      if let some tgt := aliasHit? then
        let resolved ← normalizeQualType cNs cU tgt expandAliases (aliasFuel - 1)
        if more.isEmpty then
          return some (composeQual outerConst resolved)
        let st1 ← get
        if let some nextC := resolveClassNameCanon? st1 cNs cU resolved (some cc) then
          return ← resolveMemberTypeChain nextC more outerConst expandAliases (aliasFuel - 1)
        return none
      let subCanon := manglePath (cNs ++ [cd.name, seg])
      if st.concreteClasses.contains subCanon || st.emittedClassDecls.contains subCanon then
        if more.isEmpty then
          let isU := (lookupClassDeclAny? st subCanon).map (·.isUnion) |>.getD false
          let (fp, fg) := instFullPath (cNs ++ [cd.name]) seg
          return some { ty := if isU then .unionTag fp fg else .structTag fp fg
                        isConst := outerConst }
        else
          return ← resolveMemberTypeChain subCanon more outerConst expandAliases (aliasFuel - 1)
      if more.isEmpty && st.constEnv.enumBases.contains subCanon then
        let (ep, eg) := enumFullPath st subCanon
        return some { ty := .enumTag ep eg, isConst := outerConst }
      match lookupClassBaseCanon? st cc with
      | some bc => findInHierarchy bc (hf - 1)
      | none => return none
    findInHierarchy baseClsCanon 16

  /-- Normalize a `QualType`: erases all `.templateApp`, `.arrayExpr`, `.inplaceVectorExpr`,
  and when `expandAliases := true` resolves `using`/`typedef` aliases to canonical form. -/
  private partial def normalizeQualType (curNs : List String) (usings : ScopeUsings)
      (qt : QualType) (expandAliases : Bool := false) (aliasFuel : Nat := maxAliasDepth)
      (pScope : PruneScope := {}) : MonoM QualType := do
    if aliasFuel == 0 then
      throw s!"cyclic alias template or typedef while resolving {repr qt}"
    let go (t : QualType) := normalizeQualType curNs usings t expandAliases aliasFuel pScope
    match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .auto | .nullptrTy => pure qt
    | .ptr e => pure { ty := .ptr (← go e), isConst := qt.isConst }
    | .ref e => pure (mkRefCollapsed false (← go e))
    | .rvalRef e => pure (mkRefCollapsed true (← go e))
    | .array e len? => pure { ty := .array (← go e) len?, isConst := qt.isConst }
    | .arrayExpr e lenE =>
      let e' ← go e
      let v ← evalMonoConstInt curNs usings pScope lenE
      if v < 0 then
        throw s!"negative array dimension ({v}) after template instantiation"
      pure { ty := .array e' (some v.toNat), isConst := qt.isConst }
    | .inplaceVector e cap => pure { ty := .inplaceVector (← go e) cap, isConst := qt.isConst }
    | .inplaceVectorExpr e capE =>
      let e' ← go e
      let v ← evalMonoConstInt curNs usings pScope capE
      if v < 0 then
        throw s!"negative InplaceVector capacity ({v}) after template instantiation"
      pure { ty := .inplaceVector e' v.toNat, isConst := qt.isConst }
    | .tuple ts => pure { ty := .tuple (← ts.mapM go), isConst := qt.isConst }
    | .optional e => pure { ty := .optional (← go e), isConst := qt.isConst }
    | .expected o er => pure { ty := .expected (← go o) (← go er), isConst := qt.isConst }
    | .span e => pure { ty := .span (← go e), isConst := qt.isConst }
    | .uniquePtr e => pure { ty := .uniquePtr (← go e), isConst := qt.isConst }
    | .boringArray e => pure { ty := .boringArray (← go e), isConst := qt.isConst }
    | .fnPtr ret ps => pure { ty := .fnPtr (← go ret) (← ps.mapM go), isConst := qt.isConst }
    | .anonAggregate isU flds =>
      let flds' ← flds.mapM fun f => do
        let ty' ← go f.ty
        let bw'? ← match f.bitWidth, f.bitWidthExpr with
          | some w, _ => pure (some w)
          | none, some we =>
            let v ← evalMonoConstInt curNs usings pScope we
            if v < 0 then throw s!"negative bitfield width ({v}) after template instantiation"
            pure (some v.toNat)
          | none, none => pure none
        pure { f with ty := ty', bitWidth := bw'?, bitWidthExpr := none }
      pure { ty := .anonAggregate isU flds', isConst := qt.isConst }
    | .templateApp path isG args tail =>
      let st ← get
      -- 1. Check alias template first
      if let some aliasCanon := lookupInNsTable st.nsAliasTmpls curNs usings path isG then
        let some atd := st.aliasTmpls.get? aliasCanon
          | throw s!"internal error: missing alias template '{aliasCanon}'"
        let canonArgs ← normalizeTemplateArgs atd.canonPath atd.defNs atd.defUsings
          curNs usings atd.params args
        let st1 ← get
        let env := buildSubstEnvFromArgs atd.params canonArgs none st1.constEnv
        let subTarget ← MonadExcept.ofExcept (substQualType env atd.target)
        let normTarget ← normalizeQualType atd.defNs atd.defUsings subTarget
          expandAliases (aliasFuel - 1)
        if tail.isEmpty then
          return composeQual qt.isConst normTarget
        let st2 ← get
        if let some baseC := resolveClassNameCanon? st2 atd.defNs atd.defUsings normTarget then
          if let some resolved ← resolveMemberTypeChain baseC tail qt.isConst
              expandAliases (aliasFuel - 1) then
            return resolved
        match normTarget.ty with
        | .structTag p g | .named p g | .unionTag p g =>
          return { ty := .named (p ++ tail) g, isConst := qt.isConst }
        | other =>
          throw (s!"cannot access nested member '::{String.intercalate "::" tail}' " ++
            s!"on alias template result {repr other}")
      -- 2. Check class template
      if let some clsCanon := lookupInNsTable st.nsClassTmpls curNs usings path isG then
        let some td := st.classTmpls.get? clsCanon
          | throw s!"internal error: missing class template '{clsCanon}'"
        let canonArgs ← normalizeTemplateArgs td.canonPath td.defNs td.defUsings
          curNs usings td.params args
        let (defNs, localName, isUnion) ← instantiateClassTemplate td canonArgs
        let (fp, fg) := instFullPath defNs localName
        if tail.isEmpty then
          let tag := if isUnion then CppType.unionTag fp fg else CppType.structTag fp fg
          return { ty := tag, isConst := qt.isConst }
        else
          let instCanon := manglePath (defNs ++ [localName])
          if let some resolved ← resolveMemberTypeChain instCanon tail qt.isConst
              expandAliases (aliasFuel - 1) then
            return resolved
          return { ty := .named (fp ++ tail) fg, isConst := qt.isConst }
      throw s!"unknown class or alias template '{String.intercalate "::" path}'"
    | .named path isG =>
      if !isG && path.length == 1 then
        if let some tgt := usings.typeAliases.get? path.head! then
          if tgt.ty != qt.ty then
            let resolved ← normalizeQualType curNs usings tgt expandAliases (aliasFuel - 1)
            return composeQual qt.isConst resolved
      if path.length >= 2 then
        let st ← get
        let mut resolved? : Option QualType := none
        for idx in (List.range (path.length - 1)).reverse do
          if resolved?.isNone then
            let k := idx + 1
            let pfx := path.take k
            let tail := path.drop k
            if let some baseC :=
                resolveClassNameCanon? st curNs usings (QualType.plain (.named pfx isG)) then
              resolved? ← resolveMemberTypeChain baseC tail qt.isConst expandAliases (aliasFuel - 1)
        if let some hit := resolved? then
          return hit
      if expandAliases then
        let st ← get
        if let some (aliasNs, tgt) := lookupInNsTable st.nsAliases curNs usings path isG then
          let aliasU := activeUsingsAt st aliasNs
          let resolved ← normalizeQualType aliasNs aliasU tgt true (aliasFuel - 1)
          return composeQual qt.isConst resolved
        if let some clsCanon := lookupInNsTable st.nsClasses curNs usings path isG then
          let cNs := st.concreteClassNs.getD clsCanon []
          let cd? := lookupClassDeclAny? st clsCanon
          let rawNm := cd?.map (·.name) |>.getD clsCanon
          let isU := cd?.map (·.isUnion) |>.getD false
          let (fp, fg) := instFullPath cNs rawNm
          return { ty := if isU then .unionTag fp fg else .structTag fp fg, isConst := qt.isConst }
        if let some enmCanon := lookupInNsTable st.nsEnums curNs usings path isG then
          let (ep, eg) := enumFullPath st enmCanon
          return { ty := .enumTag ep eg, isConst := qt.isConst }
      pure qt
    | .structTag path isG =>
      if expandAliases then
        let st ← get
        if let some clsCanon := lookupInNsTable st.nsClasses curNs usings path isG then
          let cNs := st.concreteClassNs.getD clsCanon []
          let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
          let (fp, fg) := instFullPath cNs rawNm
          return { ty := .structTag fp fg, isConst := qt.isConst }
      pure qt
    | .unionTag path isG =>
      if expandAliases then
        let st ← get
        if let some clsCanon := lookupInNsTable st.nsClasses curNs usings path isG then
          let cNs := st.concreteClassNs.getD clsCanon []
          let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
          let (fp, fg) := instFullPath cNs rawNm
          return { ty := .unionTag fp fg, isConst := qt.isConst }
      pure qt
    | .enumTag path isG =>
      if expandAliases then
        let st ← get
        if let some enmCanon := lookupInNsTable st.nsEnums curNs usings path isG then
          let (ep, eg) := enumFullPath st enmCanon
          return { ty := .enumTag ep eg, isConst := qt.isConst }
      pure qt

  /-- Immediate instantiation-time `if constexpr` dead-branch pruning & `static_assert` checking
  BEFORE scanning instantiated bodies for nested instantiations (also handles lambdas,
  shadowing via `PruneScope`, and block-scoped `using` aliases). -/
  private partial def pruneIfConstexprExpr (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (e : CppExpr) : MonoM CppExpr := do
    match e with
    | .lambda defCap caps ps rt? isMut body =>
      let caps' ← caps.mapM fun
        | .initVal nm ie => do
          pure (.initVal nm (← pruneIfConstexprExpr curNs usings pScope ie))
        | .initRef nm ie => do
          pure (.initRef nm (← pruneIfConstexprExpr curNs usings pScope ie))
        | other => pure other
      let ps' ← ps.mapM fun p => do
        let d'? ← p.defaultVal.mapM (pruneIfConstexprExpr curNs usings pScope)
        pure { p with defaultVal := d'? }
      let st ← get
      let mEnv := pScope.toMiniEnv
      let mut lamScope := pScope.shadowParams ps'
      for c in caps' do
        match c with
        | .initVal nm ie =>
          let it? := (inferMiniExprTy st curNs usings mEnv ie).map (·.stripRef)
          lamScope := lamScope.shadowVar nm it?
        | .initRef nm ie =>
          let it? := (inferMiniExprTy st curNs usings mEnv ie).map fun t =>
            QualType.plain (.ref t.stripRef)
          lamScope := lamScope.shadowVar nm it?
        | _ => pure ()
      let (body', _, _) ← pruneIfConstexprStmtList curNs usings lamScope body
      pure (.lambda defCap caps' ps' rt? isMut body')
    | other =>
      AstMap.mapExprChildrenM (pruneIfConstexprExpr curNs usings pScope) other

  private partial def pruneIfConstexprStmtList (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (stmts : List CppStmt) :
      MonoM (List CppStmt × PruneScope × ScopeUsings) := do
    let mut curScope := pScope
    let mut curU := usings
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', nextS, nextU) ← pruneIfConstexprStmt curNs curU curScope s
      curScope := nextS
      curU := nextU
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, curScope, curU)

  private partial def pruneIfConstexprStmt (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (s : CppStmt) :
      MonoM (CppStmt × PruneScope × ScopeUsings) := do
    match s with
    | .empty => pure (.empty, pScope, usings)
    | .block ss =>
      let (ss', _, _) ← pruneIfConstexprStmtList curNs usings pScope ss
      pure (.block ss', pScope, usings)
    | .usingStmt u =>
      match u with
      | .typeAlias alias tgt =>
        let tgt' ← try normalizeQualType curNs usings tgt true maxAliasDepth pScope
          catch _ => pure tgt
        let u' := { usings with typeAliases := usings.typeAliases.insert alias tgt' }
        pure (.usingStmt u, pScope, u')
      | other => pure (.usingStmt u, pScope, updateScopeUsings usings other)
    | .ifConstexprStmt cond thn els? =>
      let vc ← evalMonoConstInt curNs usings pScope cond
      if vc != 0 then
        let (thn', _, _) ← pruneIfConstexprStmt curNs usings pScope thn
        pure (wrapScopedBranch thn', pScope, usings)
      else match els? with
        | some els =>
          let (els', _, _) ← pruneIfConstexprStmt curNs usings pScope els
          pure (wrapScopedBranch els', pScope, usings)
        | none => pure (.empty, pScope, usings)
    | .staticAssertStmt cond msg =>
      let vc ← evalMonoConstInt curNs usings pScope cond
      if vc == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.staticAssertStmt (.intLit 1 .none true) msg, pScope, usings)
    | .decl ty nm (.expr e) =>
      let e' ← pruneIfConstexprExpr curNs usings pScope e
      let rty? ← try pure (some (← normalizeQualType curNs usings ty true maxAliasDepth pScope))
        catch _ => pure none
      let isC := ty.isConst || (rty?.map (·.isConst) |>.getD false)
      if isC then
        let res? ← try
          let rty ← match rty? with
            | some t => pure t
            | none => normalizeQualType curNs usings ty true maxAliasDepth pScope
          let c ← evalMonoConstTyped curNs usings pScope e'
          let st ← get
          let sc := pScope.toConstEvalScope st curNs usings
          let nv := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase rty c.val
            (some (sc.lookupEnumBaseAt none))
          pure (some (rty, nv))
        catch _ => pure none
        if let some (rty, nv) := res? then
          return (.decl ty nm (.expr e'), pScope.addConst nm rty nv, usings)
      pure (.decl ty nm (.expr e'), pScope.shadowVar nm (rty?.orElse fun () => some ty), usings)
    | .autoDecl ty nm e =>
      let e' ← pruneIfConstexprExpr curNs usings pScope e
      if ty.isConst && ty.ty == .auto then
        let res? ← try
          let c ← evalMonoConstTyped curNs usings pScope e'
          let st ← get
          let cTy := qualTypeOfConstInt c
          let infTy := match inferMiniExprTy st curNs usings pScope.toMiniEnv e' with
            | some t =>
              let rt := resolveTypeInMono st curNs usings t.stripRef
              match rt.ty with
              | .enumTag _ _ => rt
              | _ => cTy
            | none => cTy
          pure (some (infTy, c.val))
        catch _ => pure none
        if let some (infTy, cv) := res? then
          return (.autoDecl ty nm e', pScope.addConst nm infTy cv, usings)
      let st ← get
      let infTy? := (inferMiniExprTy st curNs usings pScope.toMiniEnv e').map (applyAutoQual ty)
      pure (.autoDecl ty nm e', pScope.shadowVar nm infTy?, usings)
    | .decl ty nm init =>
      let init' ← AstMap.mapInitValExprsM (pruneIfConstexprExpr curNs usings pScope) init
      let rty? ← try pure (some (← normalizeQualType curNs usings ty true maxAliasDepth pScope))
        catch _ => pure (some ty)
      pure (.decl ty nm init', pScope.shadowVar nm rty?, usings)
    | .ctorDecl ty nm args =>
      let args' ← args.mapM (pruneIfConstexprExpr curNs usings pScope)
      let rty? ← try pure (some (← normalizeQualType curNs usings ty true maxAliasDepth pScope))
        catch _ => pure (some ty)
      pure (.ctorDecl ty nm args', pScope.shadowVar nm rty?, usings)
    | .structBindDecl isC isR vars e =>
      let e' ← pruneIfConstexprExpr curNs usings pScope e
      let sc' := vars.foldl (fun acc v =>
        if v.isDiscard then acc else acc.shadowVar v.name none) pScope
      pure (.structBindDecl isC isR vars e', sc', usings)
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM (pruneIfConstexprExpr curNs usings pScope)
      let tgts' ← AstMap.mapCallTargetLValsM
        (AstMap.mapLValExprsM (pruneIfConstexprExpr curNs usings pScope)) tgts
      let mut sc' := pScope
      for t in tgts' do
        if let .decl ty nm := t then
          let rty? ← try pure (some (← normalizeQualType curNs usings ty true maxAliasDepth sc'))
            catch _ => pure (some ty)
          sc' := sc'.shadowVar nm rty?
      pure (.callStmt tgts' fn isG args', sc', usings)
    | .tryStmt ty nm e =>
      let e' ← pruneIfConstexprExpr curNs usings pScope e
      let rty? ← try pure (some (← normalizeQualType curNs usings ty true maxAliasDepth pScope))
        catch _ => pure (some ty)
      pure (.tryStmt ty nm e', pScope.shadowVar nm rty?, usings)
    | .ifStmt c t e? =>
      let c' ← pruneIfConstexprExpr curNs usings pScope c
      let (t', _, _) ← pruneIfConstexprStmt curNs usings pScope t
      let e'? ← match e? with
        | some els =>
          let (ep, _, _) ← pruneIfConstexprStmt curNs usings pScope els
          pure (some ep)
        | none => pure none
      pure (.ifStmt c' t' e'?, pScope, usings)
    | .whileStmt c b =>
      let c' ← pruneIfConstexprExpr curNs usings pScope c
      let (b', _, _) ← pruneIfConstexprStmt curNs usings pScope b
      pure (.whileStmt c' b', pScope, usings)
    | .doWhileStmt b c =>
      let (b', _, _) ← pruneIfConstexprStmt curNs usings pScope b
      let c' ← pruneIfConstexprExpr curNs usings pScope c
      pure (.doWhileStmt b' c', pScope, usings)
    | .forStmt i? c? st? b =>
      let (i'?, forScope, forU) ← match i? with
        | some (.block ss) =>
          let (ss', l', u') ← pruneIfConstexprStmtList curNs usings pScope ss
          pure (some (.block ss'), l', u')
        | some i =>
          let (ip, l', u') ← pruneIfConstexprStmt curNs usings pScope i
          pure (some ip, l', u')
        | none => pure (none, pScope, usings)
      let c'? ← c?.mapM (pruneIfConstexprExpr curNs forU forScope)
      let st'? ← match st? with
        | some stS =>
          let (sp, _, _) ← pruneIfConstexprStmt curNs forU forScope stS; pure (some sp)
        | none => pure none
      let (b', _, _) ← pruneIfConstexprStmt curNs forU forScope b
      pure (.forStmt i'? c'? st'? b', pScope, usings)
    | .rangeFor ty v r b =>
      let r' ← pruneIfConstexprExpr curNs usings pScope r
      let vTy? := if ty.hasAuto then none else some ty
      let (b', _, _) ← pruneIfConstexprStmt curNs usings (pScope.shadowVar v vTy?) b
      pure (.rangeFor ty v r' b', pScope, usings)
    | .switchStmt sc arms =>
      let sc' ← pruneIfConstexprExpr curNs usings pScope sc
      let arms' ← arms.mapM fun a => do
        let vs' ← a.vals.mapM (pruneIfConstexprExpr curNs usings pScope)
        let (bd', _, _) ← pruneIfConstexprStmtList curNs usings pScope a.body
        pure { a with vals := vs', body := bd' }
      pure (.switchStmt sc' arms', pScope, usings)
    | .labelStmt lbl inner =>
      let (inner', nextS, nextU) ← pruneIfConstexprStmt curNs usings pScope inner
      pure (.labelStmt lbl inner', nextS, nextU)
    | other =>
      let s' ← AstMap.mapStmtChildrenM (pruneIfConstexprExpr curNs usings pScope)
        (AstMap.mapLValExprsM (pruneIfConstexprExpr curNs usings pScope))
        (fun st => do pure (← pruneIfConstexprStmt curNs usings pScope st).1) other
      pure (s', pScope, usings)

  /-- Select the best matching class template definition for `td<canonArgs>`:
  1. Exact match in `explicitSpecs` (rejecting duplicates).
  2. Unique most-specialized match in `partialSpecs` via `isMoreSpecializedClassSpec`
     (rejecting ambiguous ties).
  3. Primary template `td`. -/
  private partial def selectClassTemplateImpl (td : ClassTemplateDef)
      (canonArgs : List CanonTemplateArg) (selfInfo : String × List String × Bool) :
      MonoM SelectedClassImpl := do
    -- 1. Check explicit specializations first
    let mut explicitHits : List ClassSpecDef := []
    for es in td.explicitSpecs do
      let esCanon ← normalizeTemplateArgs td.canonPath td.defNs td.defUsings
        es.defNs es.defUsings td.params es.specArgs
      if canonArgsEq esCanon canonArgs then
        explicitHits := explicitHits ++ [es]
    let explicitDefined := explicitHits.filter (!·.cd.isForwardDecl)
    let explicitPool := if explicitDefined.isEmpty then explicitHits else explicitDefined
    if explicitPool.length > 1 then
      throw (s!"duplicate explicit specialization of class template '{td.canonPath}' " ++
        s!"for '{ppInstantiation td.canonPath canonArgs}'")
    if let [es] := explicitPool then
      let stE ← get
      return {
        cd := es.cd, defNs := es.defNs, defUsings := es.defUsings
        substEnv := { selfClass? := some selfInfo, constEnv := stE.constEnv }
        oolMethods := es.oolMethods, oolCtors := es.oolCtors, oolDtors := es.oolDtors
        oolAssigns := es.oolAssigns, oolOps := es.oolOps, oolBindMode := true
      }
    -- 2. Check partial specializations and rank via skolemized partial ordering
    let st ← get
    let resolveTmpl (dNs : List String) (dU : ScopeUsings) (p : List String) (isG : Bool) :
        Option String :=
      lookupInNsTable st.nsClassTmpls dNs dU p isG
    let mut partialHits : List (ClassSpecDef × DeduceBindings) := []
    for ps in td.partialSpecs do
      let qArgs := ps.specArgs.map
        (qualPatternArg st ps.defNs ps.defUsings (tparamNameSet ps.params))
      match matchClassPartialSpec st.mangleReg.instOrigin (resolveTmpl ps.defNs ps.defUsings)
          st.constEnv ps.params qArgs canonArgs
          (expandAliasAppInDeduce st ps.defNs ps.defUsings)
          (some (st.toConstEvalScope ps.defNs ps.defUsings)) with
      | .ok binds => partialHits := partialHits ++ [(ps, binds)]
      | .error _ => pure ()
    let partialDefined := partialHits.filter fun (ps, _) => !ps.cd.isForwardDecl
    let partialPool := if partialDefined.isEmpty then partialHits else partialDefined
    match partialPool with
    | [] =>
      -- 3. Primary template fallback
      return {
        cd := td.cd, defNs := td.defNs, defUsings := td.defUsings
        substEnv := buildSubstEnvFromArgs td.params canonArgs (some selfInfo) st.constEnv
        oolMethods := td.oolMethods, oolCtors := td.oolCtors, oolDtors := td.oolDtors
        oolAssigns := td.oolAssigns, oolOps := td.oolOps, oolBindMode := false
      }
    | [(ps, binds)] =>
      return {
        cd := ps.cd, defNs := ps.defNs, defUsings := ps.defUsings
        substEnv := buildSubstEnvFromBinds binds (some selfInfo) st.constEnv
        oolMethods := ps.oolMethods, oolCtors := ps.oolCtors, oolDtors := ps.oolDtors
        oolAssigns := ps.oolAssigns, oolOps := ps.oolOps, oolBindMode := true
      }
    | _ =>
      let indexed := partialPool.zipIdx
      let winners := indexed.filter fun ((psA, _), idxA) =>
        let qA := psA.specArgs.map
          (qualPatternArg st psA.defNs psA.defUsings (tparamNameSet psA.params))
        let scA := mkDeduceScope st psA.defNs psA.defUsings
        indexed.all fun ((psB, _), idxB) =>
          idxA == idxB ||
          let qB := psB.specArgs.map
            (qualPatternArg st psB.defNs psB.defUsings (tparamNameSet psB.params))
          let scB := mkDeduceScope st psB.defNs psB.defUsings
          isMoreSpecializedClassSpec st.mangleReg.instOrigin st.constEnv
            scA psA.params qA scB psB.params qB
      match winners with
      | [((psW, bindsW), _)] =>
        return {
          cd := psW.cd, defNs := psW.defNs, defUsings := psW.defUsings
          substEnv := buildSubstEnvFromBinds bindsW (some selfInfo) st.constEnv
          oolMethods := psW.oolMethods, oolCtors := psW.oolCtors, oolDtors := psW.oolDtors
          oolAssigns := psW.oolAssigns, oolOps := psW.oolOps, oolBindMode := true
        }
      | _ =>
        throw (s!"ambiguous partial specialization of class template '{td.canonPath}' " ++
          s!"for '{ppInstantiation td.canonPath canonArgs}'")

  /-- Lazily instantiate all regular methods named `methName` on instantiated class `clsCanon`
  (and recursively along its base class chain if inherited). -/
  private partial def ensureLazyClassMethod (clsCanon : String) (methName : String) :
      MonoM Unit := do
    let st0 ← get
    let seen := st0.instLazyMethods.getD clsCanon {}
    if !seen.contains methName then
      modify fun s =>
        { s with instLazyMethods := s.instLazyMethods.insert clsCanon (seen.insert methName) }
      let entries := (st0.lazyClassMethods.getD clsCanon []).filter (·.md.name == methName)
      for ent in entries do
        let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
          mkClassMiniEnv ent.clsDefNs ent.clsLocalName ent.clsIsUnion ent.clsCanon
            ent.clsFields isC ps ent.md.isStatic
        let entScope := (PruneScope.ofConstLocs ent.clsConstLocs).shadowFields ent.clsFields
        let mdFinal ← monoMethodDecl ent.clsDefNs ent.clsDefUsings entScope
          (mkMini ent.md.isConst) ent.md
        modify fun s =>
          let prevExtra := s.extraClassMethods.getD clsCanon []
          let updEmitted := match s.emittedClassDecls.get? clsCanon with
            | some cd =>
              s.emittedClassDecls.insert clsCanon { cd with methods := cd.methods ++ [mdFinal] }
            | none => s.emittedClassDecls
          let ce' := registerConstexprMethodInEnv s.constEnv ent.clsDefNs clsCanon
            ent.clsLocalName mdFinal
          {
            s with
            constEnv := ce'
            extraClassMethods := s.extraClassMethods.insert clsCanon (prevExtra ++ [mdFinal])
            emittedClassDecls := updEmitted
          }
    -- Also propagate to concrete base class if inherited
    let st1 ← get
    if let some bc := lookupClassBaseCanon? st1 clsCanon then
      if bc != clsCanon then
        ensureLazyClassMethod bc methName

  /-- Force instantiation of all lazy methods on `clsCanon` (for `template struct Foo<...>;`). -/
  private partial def forceAllLazyClassMethods (clsCanon : String) : MonoM Unit := do
    let st ← get
    let entries := st.lazyClassMethods.getD clsCanon []
    for ent in entries do
      ensureLazyClassMethod clsCanon ent.md.name

  /-- Normalize class type aliases sequentially, recording canonical targets in `clsUsings`. -/
  private partial def normalizeClassAliasesInMono (curNs : List String) (usings : ScopeUsings)
      (aliases : List (String × QualType)) : MonoM (List (String × QualType) × ScopeUsings) := do
    let mut curU := usings
    let mut out : List (String × QualType) := []
    for (anm, aty) in aliases do
      let nty ← normalizeQualType curNs curU aty false
      let ntyCanon ← normalizeQualType curNs curU aty true
      out := out ++ [(anm, nty)]
      curU := { curU with typeAliases := curU.typeAliases.insert anm ntyCanon }
    pure (out, curU)

  /-- Resolve a class's base specifier (template base or aliased base) and update `bases`
  and `inheritBaseCtors` consistently. -/
  private partial def resolveClassBaseInMono (curNs : List String) (usings : ScopeUsings)
      (cd : ClassDecl) :
      MonoM (Option (Bool × List String) × List BaseSpec × List (Bool × List String) ×
        Option String) := do
    let (baseCls', baseOldShort?) ← match cd.baseClass, cd.baseTemplateArgs with
      | some (bIsG, bPath), some bTArgs =>
        let (bp, bg) ← resolveTemplateClassApp curNs usings bPath bIsG bTArgs
        pure (some (bg, bp), bPath.getLast?)
      | some (bIsG, bPath), none =>
        let bQt ← normalizeQualType curNs usings (QualType.plain (.named bPath bIsG)) true
        match bQt.ty with
        | .structTag bp bg | .unionTag bp bg => pure (some (bg, bp), bPath.getLast?)
        | _ => pure (some (bIsG, bPath), none)
      | bc, _ => pure (bc, none)
    let bases' := match cd.bases, baseCls' with
      | b0 :: rest, some (bg, bp) => { b0 with isGlobal := bg, basePath := bp } :: rest
      | bs, _ => bs
    let inheritBaseCtors' := match baseOldShort?, baseCls' with
      | some oldNm, some (bg, bp) =>
        cd.inheritBaseCtors.map fun (ug, up) =>
          if up.getLast? == some oldNm then (bg, bp) else (ug, up)
      | _, _ => cd.inheritBaseCtors
    pure (baseCls', bases', inheritBaseCtors', baseOldShort?)

  /-- Normalize class fields (resolving deferred `arrayExpr`/`inplaceVectorExpr`/`bitWidthExpr`). -/
  private partial def normalizeClassFieldsInMono (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (label : String)
      (fields : List CppFieldDecl) : MonoM (List CppFieldDecl) :=
    fields.mapM fun f => do
      let fty ← normalizeQualType curNs usings f.ty false maxAliasDepth pScope
      let bw'? ← match f.bitWidth, f.bitWidthExpr with
        | some w, _ => pure (some w)
        | none, some we =>
          let v ← evalMonoConstInt curNs usings pScope we
          if v < 0 then throw s!"negative bitfield width ({v}) in '{label}'"
          pure (some v.toNat)
        | none, none => pure none
      pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }

  /-- Shared 2-pass class `static constexpr` + `nestedDecls` normalization (`P0-10`, `P1-11`). -/
  private partial def monoClassConstsAndNested (curNs outerNs : List String)
      (localName canonName : String) (initUsings : ScopeUsings) (initScope : PruneScope)
      (consts : List ConstexprDecl) (nestedDecls : List CppDecl)
      (allowPass2Fallback : Bool := false) :
      MonoM (List ConstexprDecl × List CppDecl × ScopeUsings × PruneScope) := do
    let mut clsUsings := initUsings
    let preNestedUsings := withPreNestedUsings outerNs clsUsings nestedDecls
    let mut pScope := initScope
    let mut normConsts : List ConstexprDecl := []
    let mut deferredConsts : List ConstexprDecl := []
    for c in consts do
      let cty ← normalizeQualType curNs preNestedUsings c.ty false maxAliasDepth pScope
      let evalTy ← normalizeQualType curNs preNestedUsings c.ty true maxAliasDepth pScope
      let cRes? ← try
        let cInit ← prepareConstExpr curNs preNestedUsings pScope c.init
        let v ← evalMonoConstInt curNs preNestedUsings pScope cInit
        pure (some v)
      catch _ => pure none
      match cRes? with
      | some v =>
        let stC ← get
        let scC := pScope.toConstEvalScope stC curNs preNestedUsings
        let nv := normalizeConstForTyCore scC.resolveAlias scC.lookupEnumBase evalTy v
          (some (scC.lookupEnumBaseAt none))
        pScope := pScope.addConst c.name evalTy nv
        let litE := mkTypedConstExprCore scC.resolveAlias scC.lookupEnumBase evalTy nv
          (some (scC.lookupEnumBaseAt none))
        normConsts := normConsts ++ [{ c with ty := cty, init := litE }]
        recordClassConstInState curNs localName canonName c.name evalTy nv
      | none =>
        pScope := pScope.shadowVar c.name (some evalTy)
        deferredConsts := deferredConsts ++ [{ c with ty := cty }]
    let mut normNested : List CppDecl := []
    for nd in nestedDecls do
      let (nd', clsUsings', pScope') ← monoNestedDecl outerNs clsUsings pScope nd
      normNested := normNested ++ [nd']
      clsUsings := clsUsings'
      pScope := pScope'
    for c in deferredConsts do
      let cty ← normalizeQualType curNs clsUsings c.ty false maxAliasDepth pScope
      let evalTy ← normalizeQualType curNs clsUsings c.ty true maxAliasDepth pScope
      let cInit ← prepareConstExpr curNs clsUsings pScope c.init
      let vRes : Except String Int ←
        if allowPass2Fallback then
          try pure (.ok (← evalMonoConstInt curNs clsUsings pScope cInit))
          catch e => pure (.error e)
        else
          pure (.ok (← evalMonoConstInt curNs clsUsings pScope cInit))
      match vRes with
      | .ok v =>
        let stC ← get
        let scC := pScope.toConstEvalScope stC curNs clsUsings
        let nv := normalizeConstForTyCore scC.resolveAlias scC.lookupEnumBase evalTy v
          (some (scC.lookupEnumBaseAt none))
        pScope := pScope.addConst c.name evalTy nv
        let litE := mkTypedConstExprCore scC.resolveAlias scC.lookupEnumBase evalTy nv
          (some (scC.lookupEnumBaseAt none))
        normConsts := normConsts ++ [{ c with ty := cty, init := litE }]
        recordClassConstInState curNs localName canonName c.name evalTy nv
      | .error _ =>
        pScope := pScope.shadowVar c.name (some evalTy)
        normConsts := normConsts ++ [{ c with ty := cty, init := cInit }]
    pure (normConsts, normNested, clsUsings, pScope)

  /-- Normalize a parameter list sequentially, updating `PruneScope` after each named parameter
  (`P0-10`, `P2-6`, `P2-7`). -/
  private partial def normalizeParamsInMono (curNs : List String) (usings : ScopeUsings)
      (initScope : PruneScope) (defMini : MiniTypeEnv) (params : List ParamDecl) :
      MonoM (List ParamDecl × PruneScope) := do
    let mut pScope := initScope
    let mut out : List ParamDecl := []
    for p in params do
      let pty' ← normalizeQualType curNs usings p.ty false maxAliasDepth pScope
      let def'? ← p.defaultVal.mapM (monoExpr curNs usings defMini)
      out := out ++ [{ p with ty := pty', defaultVal := def'? }]
      if let some nm := p.name then
        pScope := pScope.shadowVar nm (some pty')
    pure (out, pScope)

  /-- Instantiate a class template `td` at canonical `canonArgs`, selecting the best explicit
  or partial specialization (or primary), registering lazy regular methods, and emitting the
  monomorphized `ClassDecl` in topological order. -/
  private partial def instantiateClassTemplate (td : ClassTemplateDef)
      (canonArgs : List CanonTemplateArg) : MonoM (List String × String × Bool) := do
    let localName := mangleTemplateInst td.rawName canonArgs
    let canonName := manglePath (td.defNs ++ [localName])
    let st0 ← get
    -- Fail closed on mangling collisions BEFORE consulting cache or inProgress!
    MonadExcept.ofExcept (st0.mangleReg.checkCollision canonName td.canonPath canonArgs)
    if let some cached := st0.instClassCache.get? canonName then
      return cached
    if st0.inProgress.contains canonName then
      modify fun s => { s with needsFwdDecl := s.needsFwdDecl.insert canonName }
      return (td.defNs, localName, td.cd.isUnion)
    if st0.instStack.length >= maxInstDepth then
      let curDesc := ppInstantiation td.canonPath canonArgs
      let trace := String.intercalate " -> " (st0.instStack.reverse ++ [curDesc])
      throw s!"template instantiation depth limit ({maxInstDepth}) exceeded: {trace}"
    if st0.totalInsts >= maxTotalInsts then
      throw s!"template instantiation count limit ({maxTotalInsts}) exceeded"
    let (fp, _) := instFullPath td.defNs localName
    let sel ← selectClassTemplateImpl td canonArgs (td.rawName, fp, td.cd.isUnion)
    if sel.cd.isForwardDecl then
      throw s!"cannot instantiate incomplete forward-declared class template '{td.canonPath}'"
    -- Re-check cache / inProgress after `selectClassTemplateImpl` (`P1-8`)!
    let stPre ← get
    MonadExcept.ofExcept (stPre.mangleReg.checkCollision canonName td.canonPath canonArgs)
    if let some cached := stPre.instClassCache.get? canonName then
      return cached
    if stPre.inProgress.contains canonName then
      modify fun s => { s with needsFwdDecl := s.needsFwdDecl.insert canonName }
      return (td.defNs, localName, sel.cd.isUnion)
    let reg' ← MonadExcept.ofExcept
      (stPre.mangleReg.checkAndRecord canonName td.canonPath canonArgs true)
    modify fun s => {
      s with
      mangleReg := reg'
      inProgress := s.inProgress.insert canonName
      instStack := ppInstantiation td.canonPath canonArgs :: s.instStack
      totalInsts := s.totalInsts + 1
      nsClasses := insertNsMap s.nsClasses (manglePath td.defNs) localName canonName
      concreteClassNs := s.concreteClassNs.insert canonName td.defNs
    }
    let cdSub ← MonadExcept.ofExcept
      (substClassDecl { sel.substEnv with constEnv := stPre.constEnv } localName sel.cd)
    let (baseCls', bases', inheritBaseCtors', baseOldShort?) ←
      resolveClassBaseInMono sel.defNs sel.defUsings cdSub
    let cdSubCtors := match baseOldShort?, baseCls' with
      | some oldNm, some (_, bp) =>
        rewriteBaseInitIfRenamed oldNm (bp.getLastD oldNm) cdSub.fields cdSub.ctors
      | _, _ => cdSub.ctors
    let stBase ← get
    let baseUsings := inheritBaseClassUsings stBase sel.defNs sel.defUsings baseCls'
    let (normAliases, clsUsings0) ←
      normalizeClassAliasesInMono sel.defNs baseUsings cdSub.typeAliases
    let outerNs := td.defNs ++ [localName]
    let (normConsts, normNested, clsUsings, clsScope) ←
      monoClassConstsAndNested sel.defNs outerNs localName canonName clsUsings0 {}
        cdSub.consts cdSub.nestedDecls false
    -- Check class-body `static_assert`s immediately
    for (saCond, saMsg) in cdSub.staticAsserts do
      let vc ← evalMonoConstInt sel.defNs clsUsings clsScope saCond
      if vc == 0 then
        throw s!"static assertion failed in '{ppInstantiation td.canonPath canonArgs}': \"{saMsg}\""
    let normFields ←
      normalizeClassFieldsInMono sel.defNs clsUsings clsScope canonName cdSub.fields
    let memberScope := clsScope.shadowFields normFields
    -- Merge out-of-line methods preserving per-method definition scope (`P2-3`)
    let selfInfo := (td.rawName, fp, sel.cd.isUnion)
    let clsOwnAliases : ScopeUsings := { typeAliases := clsUsings.typeAliases }
    let mergeOolUsings (oolU : ScopeUsings) : ScopeUsings :=
      (clsUsings.merge oolU).merge clsOwnAliases
    let mut mergedMethodsScoped : List (MethodDecl × List String × ScopeUsings) :=
      cdSub.methods.map fun m => (m, sel.defNs, clsUsings)
    for om in sel.oolMethods do
      let oEnv ← buildOolSubstEnv sel canonArgs selfInfo om.defNs om.defUsings om.params om.clsArgs
      let fdSub ← MonadExcept.ofExcept (substFnDecl oEnv om.fd)
      let omUsings := mergeOolUsings om.defUsings
      let normOolPs ← fdSub.params.mapM fun p => do
        pure { p with ty := ← normalizeQualType om.defNs omUsings p.ty true }
      let normClsMs ← mergedMethodsScoped.mapM fun (m, mNs, mU) => do
        let mPs ← m.params.mapM fun p => do
          pure { p with ty := ← normalizeQualType mNs mU p.ty true }
        pure ((m, mNs, mU), mPs)
      let stM ← get
      mergedMethodsScoped ← MonadExcept.ofExcept (mergeOolMethodNormalizedWithScope
        (resolveTypeInMono stM sel.defNs clsUsings) (resolveTypeInMono stM om.defNs omUsings)
        normClsMs fdSub normOolPs om.defNs omUsings)
    let mergedMethods := mergedMethodsScoped.map (·.1)
    let deletedMethods := mergedMethods.filter (·.isDeleted)
    let lazyEntries : List LazyMethodEntry :=
      (mergedMethodsScoped.filter fun (m, _, _) => !m.isDeleted).map fun (m, mNs, mU) => {
        clsCanon := canonName, clsDefNs := mNs, clsDefUsings := mU
        clsLocalName := localName, clsIsUnion := sel.cd.isUnion
        clsConstLocs := memberScope.constLocs, clsFields := normFields, md := m
      }
    -- Register preliminary concrete ClassDecl + layout + lazy methods BEFORE processing ctors/ops!
    let prelimCd : ClassDecl := {
      cdSub with
      bases := bases', baseClass := baseCls', baseTemplateArgs := none
      inheritBaseCtors := inheritBaseCtors'
      fields := normFields, typeAliases := normAliases, consts := normConsts
      nestedDecls := normNested
      methods := deletedMethods, staticAsserts := [], templateMethods := []
    }
    modify fun s =>
      let s1 := {
        s with
        emittedClassDecls := s.emittedClassDecls.insert canonName prelimCd
        classDefUsings := s.classDefUsings.insert canonName clsUsings
        lazyClassMethods := s.lazyClassMethods.insert canonName lazyEntries
      }
      s1.registerClassLayoutInMono td.defNs clsUsings canonName prelimCd mergedMethods
    if !cdSub.templateMethods.isEmpty then
      let ents := buildMemberTmplEntries canonName td.defNs clsUsings localName
        memberScope.constLocs cdSub.templateMethods
      modify fun s => { s with classTmplMethods := s.classTmplMethods.insert canonName ents }
    let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
      mkClassMiniEnv td.defNs localName sel.cd.isUnion canonName normFields isC ps
    let normFieldDefaults ← cdSub.fieldDefaults.mapM fun (nm, e) => do
      pure (nm, ← monoExpr sel.defNs clsUsings (mkMini false []) e)
    let normCtors ← cdSubCtors.mapM fun c =>
      monoCtorDecl sel.defNs clsUsings memberScope (mkMini false) c
    let normDtor? ← cdSub.dtor.mapM fun dt =>
      monoDtorDecl sel.defNs clsUsings memberScope (mkMini false []) dt
    let normAssigns ← cdSub.assignOps.mapM fun a =>
      monoAssignOpDecl sel.defNs clsUsings memberScope (mkMini false) a
    let normOps ← cdSub.operators.mapM fun o =>
      monoOperatorDecl sel.defNs clsUsings memberScope (mkMini o.isConst) o
    -- Instantiate attached out-of-line ctors, dtors, assignOps, and operators (keeping `defUsings`)
    let mut oolDecls : List (List String × CppDecl) := []
    for oc in sel.oolCtors do
      let oEnv ←
        buildOolSubstEnv sel canonArgs selfInfo oc.defNs oc.defUsings oc.params oc.clsArgs
      let cSub ← MonadExcept.ofExcept (substCtorDecl oEnv localName oc.ctor)
      let ocU := mergeOolUsings oc.defUsings
      let cFinal ← monoCtorDecl oc.defNs ocU memberScope (mkMini false) cSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineCtor [localName] cFinal)]
    for odt in sel.oolDtors do
      let oEnv ←
        buildOolSubstEnv sel canonArgs selfInfo odt.defNs odt.defUsings odt.params odt.clsArgs
      let dSub ← MonadExcept.ofExcept (substDtorDecl oEnv localName odt.dtor)
      let odtU := mergeOolUsings odt.defUsings
      let dFinal ← monoDtorDecl odt.defNs odtU memberScope (mkMini false []) dSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineDtor [localName] dFinal)]
    for oa in sel.oolAssigns do
      let oEnv ←
        buildOolSubstEnv sel canonArgs selfInfo oa.defNs oa.defUsings oa.params oa.clsArgs
      let aSub ← MonadExcept.ofExcept (substAssignOpDecl oEnv localName oa.aop)
      let oaU := mergeOolUsings oa.defUsings
      let aFinal ← monoAssignOpDecl oa.defNs oaU memberScope (mkMini false) aSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineAssignOp [localName] aFinal)]
    for oop in sel.oolOps do
      let oEnv ←
        buildOolSubstEnv sel canonArgs selfInfo oop.defNs oop.defUsings oop.params oop.clsArgs
      let opSub ← MonadExcept.ofExcept (substOperatorDecl oEnv oop.od)
      let oopU := mergeOolUsings oop.defUsings
      let opFinal ←
        monoOperatorDecl oop.defNs oopU memberScope (mkMini opSub.isConst) opSub
      let opQc := if opFinal.op == .call || td.defNs.isEmpty then [localName]
        else td.defNs ++ [localName]
      let opDecl := CppDecl.operatorDecl { opFinal with qualClass := some opQc }
      oolDecls := oolDecls ++ [(td.defNs, opDecl)]
    for ent in lazyEntries do
      if ent.md.isVirtual || ent.md.isOverride || ent.md.isFinal || ent.md.isPureVirtual ||
          (ent.md.isConstexpr && ent.md.isStatic) then
        ensureLazyClassMethod canonName ent.md.name
    let stEnd ← get
    let extraMs := stEnd.extraClassMethods.getD canonName []
    let finalCd : ClassDecl := {
      prelimCd with
      fieldDefaults := normFieldDefaults
      nestedDecls := normNested
      methods := deletedMethods ++ extraMs
      ctors := normCtors
      dtor := normDtor?
      assignOps := normAssigns
      operators := normOps
    }
    let res := (td.defNs, localName, sel.cd.isUnion)
    let fwdDecl? : List (List String × CppDecl) :=
      if stEnd.needsFwdDecl.contains canonName then
        [(td.defNs, .classDecl {
          name := localName, isClass := sel.cd.isClass, isUnion := sel.cd.isUnion
          isForwardDecl := true
        })]
      else []
    modify fun s =>
      let pending' := fwdDecl? ++ s.pendingClasses ++ [(td.defNs, .classDecl finalCd)] ++ oolDecls
      let s1 : MonoState := {
        s with
        inProgress := s.inProgress.erase canonName
        instStack := s.instStack.tail
        instClassCache := s.instClassCache.insert canonName res
        emittedClassDecls := s.emittedClassDecls.insert canonName finalCd
        pendingClasses := pending'
      }
      s1.registerClassLayoutInMono td.defNs clsUsings canonName finalCd mergedMethods
    pure res

  /-- Check whether `sp.fd.params` matches `ftd.fd.params` after substituting `spCanon`. -/
  private partial def fnSpecParamsMatch (ftd : FnTemplateDef) (spCanon : List CanonTemplateArg)
      (sp : FnSpecDef) : MonoM Bool := do
    let st0 ← get
    let env := buildSubstEnvFromArgs ftd.params spCanon none st0.constEnv
    match substFnDecl env ftd.fd with
    | .error _ => pure false
    | .ok fdSub =>
      if fdSub.params.length != sp.fd.params.length then return false
      for (pa, pb) in fdSub.params.zip sp.fd.params do
        let rA : Except String QualType ← try
          pure (.ok (← normalizeQualType ftd.defNs ftd.defUsings pa.ty true))
        catch e => pure (.error e)
        let rB : Except String QualType ← try
          pure (.ok (← normalizeQualType sp.defNs sp.defUsings pb.ty true))
        catch e => pure (.error e)
        let stNow ← get
        match rA, rB with
        | .ok ta, .ok tb =>
          if !constQualEq stNow.constEnv (stripTopValueConst ta) (stripTopValueConst tb) then
            return false
        | _, _ => return false
      pure true

  /-- Find a matching explicit function template specialization for `ftd<canonArgs>`, rejecting
  duplicates. -/
  private partial def findExplicitFnSpec? (ftd : FnTemplateDef)
      (canonArgs : List CanonTemplateArg) : MonoM (Option FnSpecDef) := do
    let st ← get
    let specs := st.fnSpecs.getD ftd.canonPath []
    if specs.isEmpty then return none
    let resolveTmpl (dNs : List String) (dU : ScopeUsings) (p : List String) (isG : Bool) :
        Option String :=
      lookupInNsTable st.nsClassTmpls dNs dU p isG
    let mut hits : List FnSpecDef := []
    for sp in specs do
      match sp.specArgs? with
      | some rawSpArgs =>
        let normRes : Except String (List CanonTemplateArg) ← try
          pure (.ok (← normalizeTemplateArgs ftd.canonPath ftd.defNs ftd.defUsings
            sp.defNs sp.defUsings ftd.params rawSpArgs))
        catch err => pure (.error err)
        if let .ok spCanon := normRes then
          if canonArgsEq spCanon canonArgs && (← fnSpecParamsMatch ftd spCanon sp) then
            hits := hits ++ [sp]
      | none =>
        let spArgTys ← sp.fd.params.mapM fun p => do
          pure (some (← normalizeQualType sp.defNs sp.defUsings p.ty true))
        let stNow ← get
        let dctx := mkDeduceCtx ftd.params stNow.mangleReg.instOrigin
          (resolveTmpl ftd.defNs ftd.defUsings) stNow.constEnv
          (constScope? := some (stNow.toConstEvalScope ftd.defNs ftd.defUsings))
          (isDerivedFrom := isQualTypeDerivedFrom stNow ftd.defNs ftd.defUsings)
        if let .ok binds := deduceFnTemplateBindings dctx ftd.params [] ftd.fd.params spArgTys then
          let finRes : Except String (List CanonTemplateArg) ← try
            let fin ← finalizeDeducedArgs ftd.canonPath ftd.defNs ftd.defUsings ftd.params binds
            pure (.ok fin)
          catch err => pure (.error err)
          if let .ok spCanon := finRes then
            if canonArgsEq spCanon canonArgs && (← fnSpecParamsMatch ftd spCanon sp) then
              hits := hits ++ [sp]
    if hits.length > 1 then
      throw (s!"duplicate explicit specialization of function template '{ftd.canonPath}' " ++
        s!"for '{ppInstantiation ftd.canonPath canonArgs}'")
    pure hits.head?

  /-- Instantiate a function template `ftd` at canonical `canonArgs` (checking explicit function
  specializations first), with immediate `if constexpr` pruning before scanning its body. -/
  private partial def instantiateFnTemplate (ftd : FnTemplateDef)
      (canonArgs : List CanonTemplateArg) : MonoM (List String × String) := do
    let baseLocal := mangleTemplateInst ftd.rawName canonArgs
    let localName := if ftd.ovIdx == 0 then baseLocal else s!"{baseLocal}__ov{ftd.ovIdx}"
    let canonName := manglePath (ftd.defNs ++ [localName])
    let originPath := if ftd.ovIdx == 0 then ftd.canonPath else s!"{ftd.canonPath}#ov{ftd.ovIdx}"
    let st0 ← get
    -- Fail closed on mangling collisions BEFORE consulting cache or inProgress!
    MonadExcept.ofExcept (st0.mangleReg.checkCollision canonName originPath canonArgs)
    if let some cached := st0.instFnCache.get? canonName then
      return cached
    if st0.inProgress.contains canonName then
      return (ftd.defNs, localName)
    if st0.instStack.length >= maxInstDepth then
      let curDesc := ppInstantiation ftd.canonPath canonArgs
      let trace := String.intercalate " -> " (st0.instStack.reverse ++ [curDesc])
      throw s!"template instantiation depth limit ({maxInstDepth}) exceeded: {trace}"
    if st0.totalInsts >= maxTotalInsts then
      throw s!"template instantiation count limit ({maxTotalInsts}) exceeded"
    let expSpec? ← findExplicitFnSpec? ftd canonArgs
    -- Re-check cache / inProgress after `findExplicitFnSpec?` (`P1-8`)!
    let stPre ← get
    MonadExcept.ofExcept (stPre.mangleReg.checkCollision canonName originPath canonArgs)
    if let some cached := stPre.instFnCache.get? canonName then
      return cached
    if stPre.inProgress.contains canonName then
      return (ftd.defNs, localName)
    let reg' ← MonadExcept.ofExcept
      (stPre.mangleReg.checkAndRecord canonName originPath canonArgs false)
    modify fun s => {
      s with
      mangleReg := reg'
      inProgress := s.inProgress.insert canonName
      instStack := ppInstantiation ftd.canonPath canonArgs :: s.instStack
      totalInsts := s.totalInsts + 1
    }
    let (useNs, useUsings, fdSub) ← match expSpec? with
      | some sp => pure (sp.defNs, sp.defUsings, sp.fd)
      | none =>
        let env := buildSubstEnvFromArgs ftd.params canonArgs none stPre.constEnv
        pure (ftd.defNs, ftd.defUsings, ← MonadExcept.ofExcept (substFnDecl env ftd.fd))
    let retTy' ← normalizeQualType useNs useUsings fdSub.retTy false
    let (params', bodyScope) ← normalizeParamsInMono useNs useUsings {} {} fdSub.params
    let sigFd : FnDecl := {
      fdSub with
      name := localName, isInline := true, isStatic := !fdSub.isExternC
      retTy := retTy', params := params'
    }
    modify fun s => {
      s with
      concreteFns := s.concreteFns.insert canonName [sigFd]
      nsFns := insertNsMap s.nsFns (manglePath ftd.defNs) localName canonName
    }
    let initMini : MiniTypeEnv := {
      locals := params'.foldl (fun m p =>
        match p.name with | some nm => m.insert nm p.ty | none => m) {}
      memBacked := mkMemBackedSet params'
    }
    let body'? ← fdSub.body.mapM fun ss => do
      let (ssP, _, _) ← pruneIfConstexprStmtList useNs useUsings bodyScope ss
      let (ssM, _, _) ← monoStmtList useNs useUsings initMini ssP
      pure ssM
    let finalFd : FnDecl := { sigFd with body := body'? }
    let res := (ftd.defNs, localName)
    modify fun s => Id.run do
      let mut ce := s.constEnv
      if finalFd.isConstexpr then
        if let some bd := finalFd.body then
          let ent : ConstEvalFn := {
            name := localName, curNs := useNs, retTy := finalFd.retTy
            params := finalFd.params, body := bd
          }
          let q := String.intercalate "::" (ftd.defNs ++ [localName])
          let keys := [canonName, q] ++ (if ftd.defNs.isEmpty then [localName] else [])
          ce := insertConstexprFnOverload ce keys ent
      return {
        s with
        inProgress := s.inProgress.erase canonName
        instStack := s.instStack.tail
        instFnCache := s.instFnCache.insert canonName res
        constEnv := ce
        pendingFns := s.pendingFns ++ [(ftd.defNs, .fnDecl finalFd)]
      }
    pure res

  /-- Instantiate a member function template on concrete/instantiated class `clsCanon`. -/
  private partial def instantiateMemberTemplate (ent : MemberTmplEntry)
      (canonArgs : List CanonTemplateArg) : MonoM (String × Bool) := do
    let baseMeth := mangleTemplateInst ent.md.name canonArgs
    let methInstName := if ent.ovIdx == 0 then baseMeth else s!"{baseMeth}__ov{ent.ovIdx}"
    let mangleKey := s!"{ent.clsCanon}::{methInstName}"
    let originKey :=
      if ent.ovIdx == 0 then s!"{ent.clsCanon}::{ent.md.name}"
      else s!"{ent.clsCanon}::{ent.md.name}#ov{ent.ovIdx}"
    let st0 ← get
    -- Fail closed on member template mangling collisions BEFORE cache check!
    MonadExcept.ofExcept (st0.mangleReg.checkCollision mangleKey originKey canonArgs)
    let seenSet := st0.instMemberMethods.getD ent.clsCanon {}
    if seenSet.contains methInstName then
      return (methInstName, ent.md.isStatic)
    let hasUserMeth :=
      ((lookupClassDeclAny? st0 ent.clsCanon).map (·.methods) |>.getD []).any
        (·.name == methInstName) ||
      (st0.lazyClassMethods.getD ent.clsCanon []).any (·.md.name == methInstName)
    if hasUserMeth then
      throw (s!"C++0 template mangling collision: member template instantiation " ++
        s!"'{ppInstantiation originKey canonArgs}' collides with existing method '{methInstName}'")
    if st0.instStack.length >= maxInstDepth then
      throw (s!"template instantiation depth limit ({maxInstDepth}) exceeded " ++
        s!"in member '{ent.md.name}'")
    if st0.totalInsts >= maxTotalInsts then
      throw s!"template instantiation count limit ({maxTotalInsts}) exceeded"
    let reg' ← MonadExcept.ofExcept
      (st0.mangleReg.checkAndRecord mangleKey originKey canonArgs false)
    modify fun s => {
      s with
      mangleReg := reg'
      instMemberMethods := s.instMemberMethods.insert ent.clsCanon (seenSet.insert methInstName)
      instStack := ppInstantiation s!"{ent.clsCanon}::{ent.md.name}" canonArgs :: s.instStack
      totalInsts := s.totalInsts + 1
    }
    let env := buildSubstEnvFromArgs ent.tparams canonArgs none st0.constEnv
    let mdSub ← MonadExcept.ofExcept (substMethodDecl env ent.md)
    let mdNamed := { mdSub with name := methInstName, isInline := true }
    let cd? := lookupClassDeclAny? st0 ent.clsCanon
    let isUnion := cd?.map (·.isUnion) |>.getD false
    let flds := cd?.map (·.fields) |>.getD []
    let mkMini (ps : List ParamDecl) : MiniTypeEnv :=
      mkClassMiniEnv ent.clsDefNs ent.clsLocalName isUnion ent.clsCanon flds mdNamed.isConst ps
        mdNamed.isStatic
    let memScope := (PruneScope.ofConstLocs ent.clsConstLocs).shadowFields flds
    let mdFinal ← monoMethodDecl ent.clsDefNs ent.clsDefUsings memScope mkMini mdNamed
    modify fun s =>
      let prevExtra := s.extraClassMethods.getD ent.clsCanon []
      let updEmitted := match s.emittedClassDecls.get? ent.clsCanon with
        | some cd =>
          s.emittedClassDecls.insert ent.clsCanon { cd with methods := cd.methods ++ [mdFinal] }
        | none => s.emittedClassDecls
      let ce' := registerConstexprMethodInEnv s.constEnv ent.clsDefNs ent.clsCanon
        ent.clsLocalName mdFinal
      {
        s with
        constEnv := ce'
        instStack := s.instStack.tail
        extraClassMethods := s.extraClassMethods.insert ent.clsCanon (prevExtra ++ [mdFinal])
        emittedClassDecls := updEmitted
      }
    pure (methInstName, mdFinal.isStatic)

  /-- Complete `DeduceBindings` into full `List CanonTemplateArg` (including variadic packs
  and sequential defaults, failing closed if any non-pack param remains unbound). -/
  private partial def finalizeDeducedArgs (label : String) (tmplNs : List String)
      (tmplUsings : ScopeUsings) (tparams : List TemplateParam) (binds : DeduceBindings) :
      MonoM (List CanonTemplateArg) := do
    let stInit ← get
    let mut env : SubstEnv := {
      typeMap := binds.typeBinds, valMap := binds.valBinds
      typePackMap := binds.typePackBinds, valPackMap := binds.valPackBinds
      constEnv := stInit.constEnv
    }
    let mut out : List CanonTemplateArg := []
    for tp in tparams do
      match tp with
      | .typeParam nm defTy? =>
        if let some ty := binds.typeBinds.get? nm then
          out := out ++ [.typeArg ty]
        else if let some defRaw := defTy? then
          env := { env with constEnv := (← get).constEnv }
          let defSub ← MonadExcept.ofExcept (substQualType env defRaw)
          let defNorm ← normalizeQualType tmplNs tmplUsings defSub true
          out := out ++ [.typeArg defNorm]
          env := { env with typeMap := env.typeMap.insert nm defNorm }
        else
          throw s!"could not deduce template type parameter '{nm}' for '{label}'"
      | .nonTypeParam ptyRaw nm defVal? =>
        if let some (vty, v) := binds.valBinds.get? nm then
          let vtyNorm ← normalizeQualType tmplNs tmplUsings vty true
          let st ← get
          let sc := st.toConstEvalScope tmplNs tmplUsings
          let normV := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase vtyNorm v
            (some (sc.lookupEnumBaseAt none))
          out := out ++ [.valArg vtyNorm normV]
          env := {
            env with
            valMap := env.valMap.insert nm (vtyNorm, normV)
            constEnv := st.constEnv
          }
        else if let some defRaw := defVal? then
          env := { env with constEnv := (← get).constEnv }
          let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
          let pty ← normalizeQualType tmplNs tmplUsings ptySub true
          env := { env with constEnv := (← get).constEnv }
          let defSub ← MonadExcept.ofExcept (substExpr env defRaw)
          let rawV ← evalMonoConstInt tmplNs tmplUsings {} defSub
          let st ← get
          let sc := st.toConstEvalScope tmplNs tmplUsings
          let normV := normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase pty rawV
            (some (sc.lookupEnumBaseAt none))
          out := out ++ [.valArg pty normV]
          env := { env with valMap := env.valMap.insert nm (pty, normV), constEnv := st.constEnv }
        else
          throw s!"could not deduce non-type template parameter '{nm}' for '{label}'"
      | .typePackParam nm =>
        let ts := binds.typePackBinds.getD nm []
        out := out ++ ts.map .typeArg
        env := { env with typePackMap := env.typePackMap.insert nm ts }
      | .nonTypePackParam ptyRaw nm =>
        env := { env with constEnv := (← get).constEnv }
        let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
        let pty ← normalizeQualType tmplNs tmplUsings ptySub true
        let (_, vs) := binds.valPackBinds.getD nm (pty, [])
        let st ← get
        let sc := st.toConstEvalScope tmplNs tmplUsings
        let normVs := vs.map fun v =>
          normalizeConstForTyCore sc.resolveAlias sc.lookupEnumBase pty v
            (some (sc.lookupEnumBaseAt none))
        out := out ++ normVs.map (.valArg pty)
        env := { env with valPackMap := env.valPackMap.insert nm (pty, normVs) }
    pure out

  /-- Normalize explicit prefix args for a function or member template (handling packs). -/
  private partial def normalizeExplicitPrefix (label : String) (defNs : List String)
      (defUsings : ScopeUsings) (curNs : List String) (usings : ScopeUsings)
      (tparams : List TemplateParam) (rawExplicitArgs : List TemplateArg) :
      MonoM (List CanonTemplateArg) := do
    if rawExplicitArgs.isEmpty then return []
    let hasPack := hasAnyPackParam tparams
    if !hasPack then
      normalizeTemplateArgs label defNs defUsings curNs usings
        (tparams.take rawExplicitArgs.length) rawExplicitArgs
    else
      let prefixParams := tparams.dropLast
      if rawExplicitArgs.length <= prefixParams.length then
        normalizeTemplateArgs label defNs defUsings curNs usings
          (prefixParams.take rawExplicitArgs.length) rawExplicitArgs
      else
        normalizeTemplateArgs label defNs defUsings curNs usings tparams rawExplicitArgs

  /-- Shared template selection engine for free function templates and member templates. -/
  private partial def selectBestCallableTemplate {α : Type} (curNs : List String)
      (usings : ScopeUsings) (cands : List α) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType)) (argIsLVals : List Bool)
      (noCandMsg ambigMsg : String) (getLabel : α → String)
      (getDefNs : α → List String) (getDefUsings : α → ScopeUsings)
      (getTParams : α → List TemplateParam) (getFnParams : α → List ParamDecl) :
      MonoM (α × List CanonTemplateArg × List Nat) := do
    let normArgTys ← argTys.mapM fun a? =>
      a?.mapM fun a => try normalizeQualType curNs usings a true catch _ => pure a
    let mut viable : List (α × List CanonTemplateArg × List Nat) := []
    let mut lastErr : String := noCandMsg
    for c in cands do
      let tps := getTParams c
      let fps := getFnParams c
      let lbl := getLabel c
      let dNs := getDefNs c
      let dU := getDefUsings c
      if !hasAnyPackParam tps && rawExplicitArgs.length > tps.length then
        lastErr := s!"too many template arguments for '{lbl}'"
        continue
      let prefRes : Except String (List CanonTemplateArg) ← try
        pure (.ok (← normalizeExplicitPrefix lbl dNs dU curNs usings tps rawExplicitArgs))
      catch err => pure (.error err)
      match prefRes with
      | .error err => lastErr := err; continue
      | .ok explicitCanon =>
        let stNow ← get
        let resTmpl (p : List String) (isG : Bool) : Option String :=
          lookupInNsTable stNow.nsClassTmpls dNs dU p isG
        let dctx := mkDeduceCtx tps stNow.mangleReg.instOrigin resTmpl stNow.constEnv
          (expandAliasApp := expandAliasAppInDeduce stNow dNs dU)
          (constScope? := some (stNow.toConstEvalScope dNs dU))
          (isDerivedFrom := isQualTypeDerivedFrom stNow dNs dU)
        match deduceFnTemplateBindings dctx tps explicitCanon fps normArgTys argIsLVals with
        | .error err => lastErr := err; continue
        | .ok binds =>
          let finRes : Except String (List CanonTemplateArg) ← try
            pure (.ok (← finalizeDeducedArgs lbl dNs dU tps binds))
          catch err => pure (.error err)
          match finRes with
          | .error err => lastErr := err; continue
          | .ok fullArgs =>
            let stFin ← get
            let env := buildSubstEnvFromArgs tps fullArgs none stFin.constEnv
            match substParamList env fps with
            | .error err => lastErr := err; continue
            | .ok (instPsRaw, _) =>
              let normPsRes : Except String (List ParamDecl) ← try
                let mut pSc : PruneScope := {}
                let mut nps : List ParamDecl := []
                for p in instPsRaw do
                  let pty' ← normalizeQualType dNs dU p.ty true maxAliasDepth pSc
                  nps := nps ++ [{ p with ty := pty' }]
                  if let some nm := p.name then pSc := pSc.shadowVar nm (some pty')
                pure (.ok nps)
              catch err => pure (.error err)
              match normPsRes with
              | .error err => lastErr := err; continue
              | .ok instPs =>
                let stRk ← get
                let scFin := stRk.toConstEvalScope dNs dU
                let isDerivFin := isQualTypeDerivedFrom stRk dNs dU
                match rankInstantiatedFnParams scFin.resolveAlias scFin.lookupEnumBase isDerivFin
                    instPs normArgTys argIsLVals scFin.isScopedEnum with
                | some rk => viable := viable ++ [(c, fullArgs, rk)]
                | none =>
                  lastErr := s!"incompatible call arguments for '{lbl}'"
                  continue
    if viable.isEmpty then throw lastErr
    let stNow ← get
    MonadExcept.ofExcept (pickUniqueBestTemplate stNow ambigMsg
      getDefNs getDefUsings getTParams getFnParams viable)

  /-- Select the unique best function template candidate + its conversion rank vector. -/
  private partial def selectBestFnTemplate (curNs : List String) (usings : ScopeUsings)
      (cands : List FnTemplateDef) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType)) (argIsLVals : List Bool := []) :
      MonoM (FnTemplateDef × List CanonTemplateArg × List Nat) :=
    let nm := (cands.head?.map (·.canonPath)).getD "<template>"
    selectBestCallableTemplate curNs usings cands rawExplicitArgs argTys argIsLVals
      "no viable function template candidate"
      s!"ambiguous call to overloaded function template '{nm}'"
      (·.canonPath) (·.defNs) (·.defUsings) (·.params) (·.fd.params)

  /-- Deduce and select the unique best function template candidate from `cands`. -/
  private partial def selectAndInstantiateFnTemplate (curNs : List String) (usings : ScopeUsings)
      (cands : List FnTemplateDef) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType))
      (argIsLVals : List Bool := []) : MonoM (List String × String) := do
    let (winner, args, _) ←
      selectBestFnTemplate curNs usings cands rawExplicitArgs argTys argIsLVals
    instantiateFnTemplate winner args

  /-- Arbitrate between concrete overloads and function templates according to C++
  conversion-rank Pareto dominance (`[over.match.best]`, `P0-5`, `P0-9`). -/
  private partial def tryResolveFnOrConcrete (curNs : List String) (usings : ScopeUsings)
      (fnPath : List String) (isG : Bool) (fnCanon : String)
      (argTys : List (Option QualType)) (argLVals : List Bool) :
      MonoM (Option (List String × Bool)) := do
    let st ← get
    let concFns := match lookupInNsTable st.nsFns curNs usings fnPath isG with
      | some cCanon => st.concreteFns.getD cCanon []
      | none => []
    let hasUnknown := argTys.any (·.isNone)
    let concFrontier := concreteFnRankFrontier st curNs usings concFns argTys argLVals
    if !hasUnknown && concFrontier.any rankListIsExact then
      return none
    let hasConcArity := concFns.any fun fd =>
      argTys.length ≤ fd.params.length &&
        (fd.params.drop argTys.length).all (·.defaultVal.isSome)
    let cands := st.fnTmpls.getD fnCanon []
    let tmplRes : Except String (FnTemplateDef × List CanonTemplateArg × List Nat) ← try
      pure (.ok (← selectBestFnTemplate curNs usings cands [] argTys argLVals))
    catch err => pure (.error err)
    match arbitrateConcreteVsTemplate s!"function '{String.intercalate "::" fnPath}'"
        concFrontier hasConcArity hasUnknown tmplRes with
    | .pickTemplate winner fullArgs =>
      let (fNs, fLocal) ← instantiateFnTemplate winner fullArgs
      pure (some (instFullPath fNs fLocal))
    | .pickConcrete => pure none
    | .fail err => throw err

  private partial def monoMethodDecl (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (mkMini : List ParamDecl → MiniTypeEnv)
      (md : MethodDecl) : MonoM MethodDecl := do
    let retTy' ← normalizeQualType curNs usings md.retTy false maxAliasDepth pScope
    let defMini : MiniTypeEnv := { enclosingClass? := (mkMini []).enclosingClass? }
    let (params', bodyScope) ← normalizeParamsInMono curNs usings pScope defMini md.params
    let body'? ← md.body.mapM fun ss => do
      let (ssP, _, _) ← pruneIfConstexprStmtList curNs usings bodyScope ss
      let (ssM, _, _) ← monoStmtList curNs usings (mkMini params') ssP
      pure ssM
    pure { md with retTy := retTy', params := params', body := body'? }

  private partial def monoCtorDecl (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (mkMini : List ParamDecl → MiniTypeEnv)
      (c : CtorDecl) : MonoM CtorDecl := do
    let defMini : MiniTypeEnv := { enclosingClass? := (mkMini []).enclosingClass? }
    let (params', bodyScope) ← normalizeParamsInMono curNs usings pScope defMini c.params
    let mEnv := mkMini params'
    let inits' ← c.inits.mapM fun mi => do
      pure { mi with args := ← mi.args.mapM (monoExpr curNs usings mEnv) }
    let body'? ← c.body.mapM fun ss => do
      let (ssP, _, _) ← pruneIfConstexprStmtList curNs usings bodyScope ss
      let (ssM, _, _) ← monoStmtList curNs usings mEnv ssP
      pure ssM
    pure { c with params := params', inits := inits', body := body'? }

  private partial def monoDtorDecl (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (mEnv : MiniTypeEnv) (dt : DtorDecl) :
      MonoM DtorDecl := do
    let body'? ← dt.body.mapM fun ss => do
      let (ssP, _, _) ← pruneIfConstexprStmtList curNs usings pScope ss
      let (ssM, _, _) ← monoStmtList curNs usings mEnv ssP
      pure ssM
    pure { dt with body := body'? }

  private partial def monoAssignOpDecl (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (mkMini : List ParamDecl → MiniTypeEnv)
      (a : AssignOpDecl) : MonoM AssignOpDecl := do
    let retTy' ← normalizeQualType curNs usings a.retTy false maxAliasDepth pScope
    let defMini : MiniTypeEnv := { enclosingClass? := (mkMini []).enclosingClass? }
    let ([p'], bodyScope) ← normalizeParamsInMono curNs usings pScope defMini [a.param]
      | throw "internal error: unexpected assignOp param list"
    let body'? ← a.body.mapM fun ss => do
      let (ssP, _, _) ← pruneIfConstexprStmtList curNs usings bodyScope ss
      let (ssM, _, _) ← monoStmtList curNs usings (mkMini [p']) ssP
      pure ssM
    pure { a with retTy := retTy', param := p', body := body'? }

  private partial def monoOperatorDecl (curNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (mkMini : List ParamDecl → MiniTypeEnv)
      (od : OperatorDecl) : MonoM OperatorDecl := do
    let retTy' ← normalizeQualType curNs usings od.retTy false maxAliasDepth pScope
    let defMini : MiniTypeEnv := { enclosingClass? := (mkMini []).enclosingClass? }
    let (params', bodyScope) ← normalizeParamsInMono curNs usings pScope defMini od.params
    let body'? ← od.body.mapM fun ss => do
      let (ssP, _, _) ← pruneIfConstexprStmtList curNs usings bodyScope ss
      let (ssM, _, _) ← monoStmtList curNs usings (mkMini params') ssP
      pure ssM
    pure { od with retTy := retTy', params := params', body := body'? }

  private partial def monoNestedDecl (outerNs : List String) (usings : ScopeUsings)
      (pScope : PruneScope) (d : CppDecl) :
      MonoM (CppDecl × ScopeUsings × PruneScope) := do
    match d with
    | .classDecl cd =>
      let (subFp, subFg) := instFullPath outerNs cd.name
      let tag := if cd.isUnion then CppType.unionTag subFp subFg
        else CppType.structTag subFp subFg
      if cd.isForwardDecl then
        let u' := {
          usings with typeAliases := usings.typeAliases.insert cd.name (QualType.plain tag)
        }
        return (.classDecl cd, u', pScope)
      let subCanon := manglePath (outerNs ++ [cd.name])
      let stChk ← get
      if let some (prevTmpl, prevArgs) := stChk.mangleReg.emittedOrigins.get? subCanon then
        throw (s!"C++0 template mangling collision: nested class '{subCanon}' collides with " ++
          s!"'{ppInstantiation prevTmpl prevArgs}'")
      let (baseCls', bases', inheritBaseCtors', baseOldShort?) ←
        resolveClassBaseInMono outerNs usings cd
      let stBase ← get
      let baseU := inheritBaseClassUsings stBase outerNs usings baseCls'
      let (aliases', subUsings0) ←
        normalizeClassAliasesInMono outerNs baseU cd.typeAliases
      -- Register self alias `cd.name` BEFORE consts & nestedDecls (`P1-3`)
      let subUsingsInit : ScopeUsings := {
        subUsings0 with
        typeAliases := subUsings0.typeAliases.insert cd.name (QualType.plain tag)
      }
      let subOuterNs := outerNs ++ [cd.name]
      let (consts', nested', subUsingsSelf, subScope) ←
        monoClassConstsAndNested outerNs subOuterNs cd.name subCanon subUsingsInit pScope
          cd.consts cd.nestedDecls false
      for (saCond, saMsg) in cd.staticAsserts do
        let vc ← evalMonoConstInt outerNs subUsingsSelf subScope saCond
        if vc == 0 then throw s!"static assertion failed in '{subCanon}': \"{saMsg}\""
      let flds' ←
        normalizeClassFieldsInMono outerNs subUsingsSelf subScope subCanon cd.fields
      let subMemberScope := subScope.shadowFields flds'
      let prelimSub : ClassDecl := {
        cd with
        bases := bases', baseClass := baseCls', baseTemplateArgs := none
        inheritBaseCtors := inheritBaseCtors'
        fields := flds', typeAliases := aliases', consts := consts', nestedDecls := nested'
        staticAsserts := [], templateMethods := []
      }
      modify fun s =>
        let s1 := {
          s with
          nsClasses := insertNsMap s.nsClasses (manglePath outerNs) cd.name subCanon
          concreteClasses := s.concreteClasses.insert subCanon prelimSub
          emittedClassDecls := s.emittedClassDecls.insert subCanon prelimSub
          concreteClassNs := s.concreteClassNs.insert subCanon outerNs
          classDefUsings := s.classDefUsings.insert subCanon subUsingsSelf
          mangleReg := s.mangleReg.recordUserName subCanon
        }
        s1.registerClassLayoutInMono outerNs subUsingsSelf subCanon prelimSub
      if !cd.templateMethods.isEmpty then
        let ents := buildMemberTmplEntries subCanon outerNs subUsingsSelf cd.name
          subMemberScope.constLocs cd.templateMethods
        modify fun s => { s with classTmplMethods := s.classTmplMethods.insert subCanon ents }
      let mkMini (isC : Bool) (ps : List ParamDecl) (isSt : Bool := false) : MiniTypeEnv :=
        mkClassMiniEnv outerNs cd.name cd.isUnion subCanon flds' isC ps isSt
      let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
        pure (nm, ← monoExpr outerNs subUsingsSelf (mkMini false []) e)
      let methods' ← cd.methods.mapM fun m =>
        monoMethodDecl outerNs subUsingsSelf subMemberScope
          (fun ps => mkMini m.isConst ps m.isStatic) m
      let cdCtors := match baseOldShort?, baseCls' with
        | some oldNm, some (_, bp) =>
          rewriteBaseInitIfRenamed oldNm (bp.getLastD oldNm) flds' cd.ctors
        | _, _ => cd.ctors
      let ctors' ← cdCtors.mapM fun c =>
        monoCtorDecl outerNs subUsingsSelf subMemberScope (mkMini false) c
      let dtor'? ← cd.dtor.mapM fun dt =>
        monoDtorDecl outerNs subUsingsSelf subMemberScope (mkMini false []) dt
      let assigns' ← cd.assignOps.mapM fun a =>
        monoAssignOpDecl outerNs subUsingsSelf subMemberScope (mkMini false) a
      let ops' ← cd.operators.mapM fun o =>
        monoOperatorDecl outerNs subUsingsSelf subMemberScope
          (fun ps => mkMini o.isConst ps o.isStatic) o
      let stEnd ← get
      let extraMs := stEnd.extraClassMethods.getD subCanon []
      let cd' : ClassDecl := {
        prelimSub with
        fieldDefaults := fDefs', methods := methods' ++ extraMs
        ctors := ctors', dtor := dtor'?, assignOps := assigns', operators := ops'
      }
      modify fun s =>
        let ce1 := cd'.methods.foldl
          (fun acc md => registerConstexprMethodInEnv acc outerNs subCanon cd.name md) s.constEnv
        let s1 := {
          s with
          constEnv := ce1
          concreteClasses := s.concreteClasses.insert subCanon cd'
          emittedClassDecls := s.emittedClassDecls.insert subCanon cd'
        }
        s1.registerClassLayoutInMono outerNs subUsingsSelf subCanon cd'
      let outerU' := {
        usings with typeAliases := usings.typeAliases.insert cd.name (QualType.plain tag)
      }
      pure (.classDecl cd', outerU', pScope)
    | .enumDecl ed =>
      let baseTy ← match ed.baseTy with
        | some bt => normalizeQualType outerNs usings bt false maxAliasDepth pScope
        | none => pure (QualType.plain CppType.i32)
      let evalBaseTy ← match ed.baseTy with
        | some bt => normalizeQualType outerNs usings bt true maxAliasDepth pScope
        | none => pure (QualType.plain CppType.i32)
      let mut nextV : Int := 0
      let mut items' : List EnumItem := []
      let mut enumScope := pScope
      let mut resolvedItems : List (String × Int) := []
      let enmCanon? := ed.name.map fun enm => manglePath (outerNs ++ [enm])
      let enmPath? := ed.name.map fun enm => instFullPath outerNs enm
      if let some ec := enmCanon? then
        let stChk ← get
        if let some (prevTmpl, prevArgs) := stChk.mangleReg.emittedOrigins.get? ec then
          throw (s!"C++0 template mangling collision: nested enum '{ec}' collides with " ++
            s!"'{ppInstantiation prevTmpl prevArgs}'")
      let itemTy : QualType := match enmPath? with
        | some (ep, eg) => if ed.isScoped then QualType.mkConst (.enumTag ep eg)
                           else { evalBaseTy with isConst := true }
        | none => { evalBaseTy with isConst := true }
      for it in ed.items do
        let v ← match it.val with
          | some ve => evalMonoConstInt outerNs usings enumScope ve
          | none => pure nextV
        let stC ← get
        let scC := enumScope.toConstEvalScope stC outerNs usings
        let nv := normalizeConstForTyCore scC.resolveAlias scC.lookupEnumBase evalBaseTy v
          (some (scC.lookupEnumBaseAt none))
        nextV := nv + 1
        enumScope := enumScope.addConst it.name itemTy nv
        resolvedItems := resolvedItems ++ [(it.name, nv)]
        let litVal := mkTypedConstExprCore scC.resolveAlias scC.lookupEnumBase evalBaseTy nv
          (some (scC.lookupEnumBaseAt none))
        items' := items' ++ [{ it with val := some litVal }]
      recordEnumDeltasInState outerNs ed evalBaseTy itemTy resolvedItems true
      let outerU' := match ed.name, enmPath? with
        | some enm, some (ep, eg) =>
          {
            usings with
            typeAliases := usings.typeAliases.insert enm (QualType.plain (.enumTag ep eg))
          }
        | _, _ => usings
      let outScope := if !ed.isScoped then enumScope else pScope
      pure (.enumDecl { ed with baseTy := some baseTy, items := items' }, outerU', outScope)
    | .typedefDecl anm aty =>
      let nty ← normalizeQualType outerNs usings aty false maxAliasDepth pScope
      let ntyCanon ← normalizeQualType outerNs usings aty true maxAliasDepth pScope
      let u' := { usings with typeAliases := usings.typeAliases.insert anm ntyCanon }
      pure (.typedefDecl anm nty, u', pScope)
    | other => pure (other, usings, pScope)

  /-- Monomorphize an expression in concrete/instantiated scope `(curNs, usings, mEnv)`. -/
  private partial def monoExpr (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (e : CppExpr) : MonoM CppExpr := do
    match e with
    | .sizeofPack nm =>
      throw s!"'sizeof...({nm})' is only valid inside a variadic template"
    | .packExpand _ =>
      throw "parameter pack expansion '...' is only valid inside a variadic template"
    | .foldExpr _ _ _ _ =>
      throw "fold expression is only valid inside a variadic template"
    | .lambda defCap caps ps rt? isMut body =>
      let caps' ← caps.mapM fun
        | .initVal nm ie => do pure (.initVal nm (← monoExpr curNs usings mEnv ie))
        | .initRef nm ie => do pure (.initRef nm (← monoExpr curNs usings mEnv ie))
        | other => pure other
      let ps' ← ps.mapM fun p => do
        pure {
          p with
          ty := ← normalizeQualType curNs usings p.ty false
          defaultVal := ← p.defaultVal.mapM (monoExpr curNs usings mEnv)
        }
      let rt'? ← rt?.mapM fun r => normalizeQualType curNs usings r false
      let stNow ← get
      let bodyEnv := lambdaBodyMiniEnv stNow curNs usings mEnv caps' ps'
      let (body', _, _) ← monoStmtList curNs usings bodyEnv body
      pure (.lambda defCap caps' ps' rt'? isMut body')
    | .templateQualVar path isG targs tail =>
      if let some bExpr ← tryEvalBuiltinTypeTrait curNs usings path targs tail then
        return bExpr
      let (instPath, instIsG) ← resolveTemplateClassApp curNs usings path isG targs
      pure (.qualVar (instPath ++ tail) instIsG)
    | .templateCall path isG targs tail args =>
      let args0 ← args.mapM (monoExpr curNs usings mEnv)
      let args' ← desugarLambdaArgs curNs usings mEnv args0
      let st ← get
      -- Case 1: Class or alias template ctor / static method (`Buf<u32, 8>(...)`, `Buf<...>::init`)
      let isClsOrAlias := (lookupInNsTable st.nsClassTmpls curNs usings path isG).isSome ||
        (lookupInNsTable st.nsAliasTmpls curNs usings path isG).isSome
      if isClsOrAlias then
        let (instPath, instIsG) ← resolveTemplateClassApp curNs usings path isG targs
        if tail.isEmpty then
          return .ctorCall (QualType.plain (.structTag instPath instIsG)) args'
        else
          if let [methNm] := tail then
            ensureLazyClassMethod (manglePath instPath) methNm
          return .call (instPath ++ tail) instIsG args'
      -- Case 2: Unqualified member template call inside a class method (`for_each<F>(f)`)
      if tail.isEmpty && !isG && path.length == 1 then
        if let some clsCanon := mEnv.enclosingClass? then
          let methNm := path.head!
          let ents := lookupClassTmplMethodsInHierarchy st clsCanon methNm
          if !ents.isEmpty then
            let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
            let argLVals := args'.map (exprIsLValMini st curNs usings mEnv)
            let (mInst, isSt) ←
              selectAndInstantiateMemberTemplate curNs usings ents targs argTys argLVals
            if isSt then return .call [mInst] false args'
            else return .arrowMethodCall .thisExpr mInst args'
      -- Case 3: Function template call with explicit template args (`fn<u32, 16>(...)`)
      if tail.isEmpty then
        if let some fnCanon := lookupInNsTable st.nsFnTmpls curNs usings path isG then
          let cands := st.fnTmpls.getD fnCanon []
          let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
          let argLVals := args'.map (exprIsLValMini st curNs usings mEnv)
          let (fNs, fLocal) ←
            selectAndInstantiateFnTemplate curNs usings cands targs argTys argLVals
          let (fp, fg) := instFullPath fNs fLocal
          return .call fp fg args'
      throw s!"unknown template '{String.intercalate "::" path}' in template call"
    | .methodTemplateCall obj isArrow meth targs args =>
      let obj' ← monoExpr curNs usings mEnv obj
      let args0 ← args.mapM (monoExpr curNs usings mEnv)
      let args' ← desugarLambdaArgs curNs usings mEnv args0
      let st ← get
      let recvTy? := inferMiniExprTy st curNs usings mEnv obj'
      let clsTy? := recvTy?.bind fun rt =>
        if isArrow then
          match rt.stripRef.ty with
          | .ptr inner | .uniquePtr inner => some inner
          | _ => none
        else some rt.stripRef
      let some clsCanon :=
        clsTy?.bind (resolveClassNameCanon? st curNs usings · mEnv.enclosingClass?)
        | throw s!"cannot determine class type for member template call '{meth}<...>'"
      let ents := lookupClassTmplMethodsInHierarchy st clsCanon meth
      if ents.isEmpty then
        throw s!"class '{clsCanon}' has no member function template '{meth}'"
      let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
      let argLVals := args'.map (exprIsLValMini st curNs usings mEnv)
      let (mInst, _) ← selectAndInstantiateMemberTemplate curNs usings ents targs argTys argLVals
      if isArrow then pure (.arrowMethodCall obj' mInst args')
      else pure (.methodCall obj' mInst args')
    | .methodCall obj meth args =>
      let obj' ← monoExpr curNs usings mEnv obj
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      if let some rt := inferMiniExprTy st curNs usings mEnv obj' then
        if let some clsCanon := resolveClassNameCanon? st curNs usings rt mEnv.enclosingClass? then
          ensureLazyClassMethod clsCanon meth
          let st1 ← get
          let ents := lookupClassTmplMethodsInHierarchy st1 clsCanon meth
          if !ents.isEmpty then
            if let some (mInst, _, args'') ← tryResolveMemberOrConcrete curNs usings mEnv
                clsCanon meth (some rt.stripRef.isConst) ents args' then
              return .methodCall obj' mInst args''
      pure (.methodCall obj' meth args')
    | .arrowMethodCall ptr meth args =>
      let ptr' ← monoExpr curNs usings mEnv ptr
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      if let some pt := inferMiniExprTy st curNs usings mEnv ptr' then
        let inner? : Option QualType := match pt.stripRef.ty with
          | .ptr inner | .uniquePtr inner => some inner
          | _ => none
        if let some inner := inner? then
          if let some clsCanon :=
              resolveClassNameCanon? st curNs usings inner mEnv.enclosingClass? then
            ensureLazyClassMethod clsCanon meth
            let st1 ← get
            let ents := lookupClassTmplMethodsInHierarchy st1 clsCanon meth
            if !ents.isEmpty then
              if let some (mInst, _, args'') ← tryResolveMemberOrConcrete curNs usings mEnv
                  clsCanon meth (some inner.isConst) ents args' then
                return .arrowMethodCall ptr' mInst args''
      pure (.arrowMethodCall ptr' meth args')
    | .call fnPath isG args =>
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      -- If a local variable shadows this name (e.g., functor `f(x)`), do NOT deduce as fn template!
      if !isG && fnPath.length == 1 && mEnv.locals.contains fnPath.head! then
        return .call fnPath false args'
      -- Static class method call (`Cls::meth(...)`): trigger lazy method instantiation
      if fnPath.length >= 2 then
        let clsPath := fnPath.dropLast
        let mNm := fnPath.getLast!
        let clsCanon? :=
          (resolveClassNameCanon? st curNs usings (QualType.plain (.named clsPath isG))
            mEnv.enclosingClass?).orElse fun () =>
              if !isG && clsPath.length == 1 && st.lazyClassMethods.contains clsPath.head! then
                some clsPath.head!
              else none
        if let some cc := clsCanon? then
          ensureLazyClassMethod cc mNm
      -- Check if an enclosing class has a lazy regular method or member template with this name
      if !isG && fnPath.length == 1 then
        if let some clsCanon := mEnv.enclosingClass? then
          let methNm := fnPath.head!
          ensureLazyClassMethod clsCanon methNm
          let st1 ← get
          let ents := lookupClassTmplMethodsInHierarchy st1 clsCanon methNm
          if !ents.isEmpty then
            let thisConst := (mEnv.locals.get? "this").map fun t =>
              match t.ty with | .ptr inn => inn.isConst | _ => false
            if let some (mInst, isSt, args'') ← tryResolveMemberOrConcrete curNs usings mEnv
                clsCanon methNm thisConst ents args' then
              if isSt then return .call [mInst] false args''
              else return .arrowMethodCall .thisExpr mInst args''
      -- Check deduced free function template call vs concrete overloads
      if let some (fp, fg, args'') ←
          tryResolveFreeFnCallWithLambdas curNs usings mEnv fnPath isG args' then
        return .call fp fg args''
      pure (.call fnPath isG args')
    | other =>
      AstMap.mapExprTypesAndChildrenM
        (fun ty => normalizeQualType curNs usings ty false)
        (monoExpr curNs usings mEnv) other

  private partial def tryResolveFreeFnCallWithLambdas (curNs : List String)
      (usings : ScopeUsings) (mEnv : MiniTypeEnv) (fnPath : List String) (isG : Bool)
      (args' : List CppExpr) : MonoM (Option (List String × Bool × List CppExpr)) := do
    let st2 ← get
    let some fnCanon := lookupInNsTable st2.nsFnTmpls curNs usings fnPath isG | return none
    let hasLam := args'.any fun | .lambda _ _ _ _ _ _ => true | _ => false
    let preArgTys := args'.map (inferMiniExprTy st2 curNs usings mEnv)
    let preArgLVals := args'.map (exprIsLValMini st2 curNs usings mEnv)
    if !hasLam && !preArgTys.any (·.isNone) then
      let concFns := match lookupInNsTable st2.nsFns curNs usings fnPath isG with
        | some cCanon => st2.concreteFns.getD cCanon []
        | none => []
      if (concreteFnRankFrontier st2 curNs usings concFns preArgTys preArgLVals).any
          rankListIsExact then
        return none
    let stBefore ← get
    let args'' ← desugarLambdaArgs curNs usings mEnv args'
    let st3 ← get
    let argTys := args''.map (inferMiniExprTy st3 curNs usings mEnv)
    let argLVals := args''.map (exprIsLValMini st3 curNs usings mEnv)
    if let some (fp, fg) ← tryResolveFnOrConcrete curNs usings fnPath isG fnCanon
        argTys argLVals then
      return some (fp, fg, args'')
    if hasLam then set stBefore
    pure none

  /-- Select the unique best member function template + its conversion rank vector. -/
  private partial def selectBestMemberTemplate (curNs : List String)
      (usings : ScopeUsings) (ents : List MemberTmplEntry) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType)) (argIsLVals : List Bool := []) :
      MonoM (MemberTmplEntry × List CanonTemplateArg × List Nat) :=
    let nm := (ents.head?.map (·.md.name)).getD "<member>"
    selectBestCallableTemplate curNs usings ents rawExplicitArgs argTys argIsLVals
      "no viable member function template candidate"
      s!"ambiguous call to member function template '{nm}'"
      (fun e => e.md.name) (·.clsDefNs) (·.clsDefUsings) (·.tparams) (·.md.params)

  private partial def selectAndInstantiateMemberTemplate (curNs : List String)
      (usings : ScopeUsings) (ents : List MemberTmplEntry) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType))
      (argIsLVals : List Bool := []) : MonoM (String × Bool) := do
    let (w, args, _) ←
      selectBestMemberTemplate curNs usings ents rawExplicitArgs argTys argIsLVals
    instantiateMemberTemplate w args

  /-- Arbitrate between concrete/lazy methods and member function templates on `clsCanon`. -/
  private partial def tryResolveMemberOrConcrete (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (clsCanon meth : String) (recvIsConst : Option Bool)
      (ents : List MemberTmplEntry) (args' : List CppExpr) :
      MonoM (Option (String × Bool × List CppExpr)) := do
    let st1 ← get
    let hasLam := args'.any fun | .lambda _ _ _ _ _ _ => true | _ => false
    let preArgTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
    let preArgLVals := args'.map (exprIsLValMini st1 curNs usings mEnv)
    if !hasLam && !preArgTys.any (·.isNone) then
      if (concreteMethodRankFrontier st1 curNs usings clsCanon meth recvIsConst
          preArgTys preArgLVals).any rankListIsExact then
        return none
    let stBefore ← get
    let args'' ← desugarLambdaArgs curNs usings mEnv args'
    let st2 ← get
    let argTys := args''.map (inferMiniExprTy st2 curNs usings mEnv)
    let argLVals := args''.map (exprIsLValMini st2 curNs usings mEnv)
    let hasUnknown := argTys.any (·.isNone)
    let concFrontier := concreteMethodRankFrontier st2 curNs usings clsCanon meth recvIsConst
      argTys argLVals
    let allConcMs :=
      ((lookupClassDeclAny? st2 clsCanon).map (·.methods) |>.getD []) ++
      ((st2.lazyClassMethods.getD clsCanon []).map (·.md))
    let hasConcArity := allConcMs.any fun m =>
      m.name == meth && argTys.length ≤ m.params.length &&
        (m.params.drop argTys.length).all (·.defaultVal.isSome)
    let tmplRes : Except String (MemberTmplEntry × List CanonTemplateArg × List Nat) ← try
      pure (.ok (← selectBestMemberTemplate curNs usings ents [] argTys argLVals))
    catch err => pure (.error err)
    match arbitrateConcreteVsTemplate s!"method '{meth}'"
        concFrontier hasConcArity hasUnknown tmplRes with
    | .pickTemplate w fullArgs =>
      let (mInst, isSt) ← instantiateMemberTemplate w fullArgs
      pure (some (mInst, isSt, args''))
    | .pickConcrete =>
      if hasLam then set stBefore
      pure none
    | .fail err => throw err

  private partial def monoLVal (curNs : List String) (usings : ScopeUsings) (mEnv : MiniTypeEnv)
      (lv : CppLVal) : MonoM CppLVal :=
    AstMap.mapLValExprsM (monoExpr curNs usings mEnv) lv

  private partial def monoStmtList (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (stmts : List CppStmt) :
      MonoM (List CppStmt × MiniTypeEnv × ScopeUsings) := do
    let mut cur := mEnv
    let mut curU := usings
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next, nextU) ← monoStmt curNs curU cur s
      cur := next
      curU := nextU
      out := out ++ [s']
    pure (out, cur, curU)

  private partial def monoStmt (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (s : CppStmt) : MonoM (CppStmt × MiniTypeEnv × ScopeUsings) := do
    match s with
    | .block ss =>
      let (ss', _, _) ← monoStmtList curNs usings mEnv ss
      pure (.block ss', mEnv, usings)
    | .decl ty nm init =>
      let ty' ← normalizeQualType curNs usings ty false
      let init' ← AstMap.mapInitValExprsM (monoExpr curNs usings mEnv) init
      let mem' := if ty'.isRef || (ty'.ty matches .array _ _) then mEnv.memBacked.insert nm
        else mEnv.memBacked.erase nm
      pure (.decl ty' nm init',
        { mEnv with locals := mEnv.locals.insert nm ty', memBacked := mem' }, usings)
    | .autoDecl ty nm init =>
      let ty' ← normalizeQualType curNs usings ty false
      let init0 ← monoExpr curNs usings mEnv init
      let init' ← match init0 with
        | .lambda _ _ _ _ _ _ =>
          try desugarLambdaArgInMono curNs usings mEnv init0
          catch _ => pure init0
        | _ => pure init0
      let st ← get
      let mEnv' := match inferMiniExprTy st curNs usings mEnv init' with
        | some inf =>
          let lty := applyAutoQual ty' inf
          let mem' := if lty.isRef || (lty.ty matches .array _ _) then mEnv.memBacked.insert nm
            else mEnv.memBacked.erase nm
          { mEnv with locals := mEnv.locals.insert nm lty, memBacked := mem' }
        | none =>
          { mEnv with locals := mEnv.locals.erase nm, memBacked := mEnv.memBacked.erase nm }
      pure (.autoDecl ty' nm init', mEnv', usings)
    | .structBindDecl isC isR vars init =>
      let init' ← monoExpr curNs usings mEnv init
      let st ← get
      let mEnv' := structBindMiniEnv st curNs usings mEnv isC isR vars init'
      pure (.structBindDecl isC isR vars init', mEnv', usings)
    | .ctorDecl ty nm args =>
      let ty' ← normalizeQualType curNs usings ty false
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let mem' := if ty'.isRef || (ty'.ty matches .array _ _) then mEnv.memBacked.insert nm
        else mEnv.memBacked.erase nm
      pure (.ctorDecl ty' nm args',
        { mEnv with locals := mEnv.locals.insert nm ty', memBacked := mem' }, usings)
    | .callStmt tgts fn isG args =>
      let args0 ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      if fn.length >= 2 then
        let clsPath := fn.dropLast
        let mNm := fn.getLast!
        if let some cc := resolveClassNameCanon? st curNs usings
            (QualType.plain (.named clsPath isG)) mEnv.enclosingClass? then
          ensureLazyClassMethod cc mNm
      else if !isG && fn.length == 1 then
        if let some encC := mEnv.enclosingClass? then
          ensureLazyClassMethod encC fn.head!
      let shadowedLocal := !isG && fn.length == 1 && mEnv.locals.contains fn.head!
      let (fn', isG', args') ←
        if shadowedLocal then pure (fn, isG, args0)
        else match ← tryResolveFreeFnCallWithLambdas curNs usings mEnv fn isG args0 with
          | some (fp, fg, as) => pure (fp, fg, as)
          | none => pure (fn, isG, args0)
      let mut cur := mEnv
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .decl ty nm =>
          let ty' ← normalizeQualType curNs usings ty false
          tgts' := tgts' ++ [.decl ty' nm]
          let mem' := if ty'.isRef || (ty'.ty matches .array _ _) then cur.memBacked.insert nm
            else cur.memBacked.erase nm
          cur := { cur with locals := cur.locals.insert nm ty', memBacked := mem' }
        | .lval lv => tgts' := tgts' ++ [.lval (← monoLVal curNs usings cur lv)]
        | .discard => tgts' := tgts' ++ [.discard]
      pure (.callStmt tgts' fn' isG' args', cur, usings)
    | .forStmt i? c? st? b =>
      let (i'?, forEnv, forU) ← match i? with
        | some (.block ss) =>
          let (ss', e1, u1) ← monoStmtList curNs usings mEnv ss
          pure (some (.block ss'), e1, u1)
        | some initS =>
          let (ip, e1, u1) ← monoStmt curNs usings mEnv initS
          pure (some ip, e1, u1)
        | none => pure (none, mEnv, usings)
      let c'? ← c?.mapM (monoExpr curNs forU forEnv)
      let st'? ← match st? with
        | some stS => let (sp, _, _) ← monoStmt curNs forU forEnv stS; pure (some sp)
        | none => pure none
      let (b', _, _) ← monoStmt curNs forU forEnv b
      pure (.forStmt i'? c'? st'? b', mEnv, usings)
    | .rangeFor ty v r b =>
      let ty' ← normalizeQualType curNs usings ty false
      let r' ← monoExpr curNs usings mEnv r
      let st ← get
      if let some rt := inferMiniExprTy st curNs usings mEnv r' then
        if let some clsCanon := resolveClassNameCanon? st curNs usings rt then
          ensureLazyClassMethod clsCanon "begin"
          ensureLazyClassMethod clsCanon "end"
      let st1 ← get
      let varTy :=
        if ty'.hasAuto then
          match inferMiniExprTy st1 curNs usings mEnv r' with
          | some rt =>
            match rt.stripRef.ty with
            | .span e | .array e _ | .boringArray e | .inplaceVector e _ => applyAutoQual ty' e
            | _ => ty'
          | none => ty'
        else ty'
      let (b', _, _) ← monoStmt curNs usings
        {
          mEnv with
          locals := mEnv.locals.insert v varTy
          memBacked := if varTy.isRef then mEnv.memBacked.insert v else mEnv.memBacked.erase v
        } b
      pure (.rangeFor ty' v r' b', mEnv, usings)
    | .switchStmt sc arms =>
      let sc' ← monoExpr curNs usings mEnv sc
      let arms' ← arms.mapM fun a => do
        let vs' ← a.vals.mapM (monoExpr curNs usings mEnv)
        let (bd', _, _) ← monoStmtList curNs usings mEnv a.body
        pure { a with vals := vs', body := bd' }
      pure (.switchStmt sc' arms', mEnv, usings)
    | .labelStmt lbl inner =>
      let (inner', next, nextU) ← monoStmt curNs usings mEnv inner
      pure (.labelStmt lbl inner', next, nextU)
    | .tryStmt ty nm e =>
      let ty' ← normalizeQualType curNs usings ty false
      let e' ← monoExpr curNs usings mEnv e
      let mem' := if ty'.isRef || (ty'.ty matches .array _ _) then mEnv.memBacked.insert nm
        else mEnv.memBacked.erase nm
      pure (.tryStmt ty' nm e',
        { mEnv with locals := mEnv.locals.insert nm ty', memBacked := mem' }, usings)
    | .usingStmt u =>
      match u with
      | .typeAlias alias tgt =>
        let tgt' ← normalizeQualType curNs usings tgt false
        let tgtCanon ← normalizeQualType curNs usings tgt true
        let u' := { usings with typeAliases := usings.typeAliases.insert alias tgtCanon }
        pure (.usingStmt (.typeAlias alias tgt'), mEnv, u')
      | other =>
        pure (.usingStmt other, mEnv, updateScopeUsings usings other)
    | other =>
      let s' ← AstMap.mapStmtChildrenM (monoExpr curNs usings mEnv) (monoLVal curNs usings mEnv)
        (fun st => do pure (← monoStmt curNs usings mEnv st).1) other
      pure (s', mEnv, usings)
end

/-! ## Phase 3: Monomorphize Concrete Root Declarations & Emit Topological Output -/

private partial def monoRootDecls (curNs : List String) (inExternC : Bool) (decls : List CppDecl) :
    MonoM (List CppDecl) := do
  let mut out : List CppDecl := []
  for d in decls do
    let st ← get
    let usings := activeUsingsAt st curNs
    match d with
    | .templateClassDecl _ _ _ | .templateFnDecl _ _ _ | .templateAliasDecl _ _ _
    | .templateOperatorDecl _ _ _ | .templateOutOfLineCtor _ _ _ _
    | .templateOutOfLineDtor _ _ _ _ | .templateOutOfLineAssignOp _ _ _ _ =>
      pure ()
    | .templateExplicitInst path isG targs isFn =>
      if !isFn then
        let (instPath, _) ← resolveTemplateClassApp curNs usings path isG targs
        forceAllLazyClassMethods (manglePath instPath)
        let (pCls, pFns) ← drainPending
        out := out ++ pCls ++ pFns
      else
        let some fnCanon := lookupInNsTable st.nsFnTmpls curNs usings path isG
          | throw s!"unknown function template '{String.intercalate "::" path}' in explicit inst"
        let cands := st.fnTmpls.getD fnCanon []
        let _ ← selectAndInstantiateFnTemplate curNs usings cands targs []
        let (pCls, pFns) ← drainPending
        out := out ++ pCls ++ pFns
    | .namespaceDecl p inner =>
      let inner' ← monoRootDecls (curNs ++ p) inExternC inner
      out := out ++ inner'
    | .externCDecl inner =>
      let inner' ← monoRootDecls curNs true inner
      out := out ++ inner'
    | .usingDecl (.typeAlias alias tgt) =>
      let tgt' ← normalizeQualType curNs usings tgt false
      let (pCls, pFns) ← drainPending
      let uDecl := wrapInScope curNs inExternC (.usingDecl (.typeAlias alias tgt'))
      out := out ++ pCls ++ pFns ++ [uDecl]
    | .typedefDecl alias tgt =>
      let tgt' ← normalizeQualType curNs usings tgt false
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.typedefDecl alias tgt')]
    | .constexprDecl cd =>
      let ty' ← normalizeQualType curNs usings cd.ty false
      let evalTy ← normalizeQualType curNs usings cd.ty true
      let init' ← prepareConstExpr curNs usings {} cd.init
      let val? : Option Int ← try
        pure (some (← evalMonoConstInt curNs usings {} init'))
      catch _ => pure none
      if let some v := val? then
        let stC ← get
        let scC := stC.toConstEvalScope curNs usings
        let nv := normalizeConstForTyCore scC.resolveAlias scC.lookupEnumBase evalTy v
          (some (scC.lookupEnumBaseAt none))
        recordTopConstexprInState curNs cd.name evalTy nv
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++
        [wrapInScope curNs inExternC (.constexprDecl { cd with ty := ty', init := init' })]
    | .staticAssert c msg =>
      let c' ← prepareConstExpr curNs usings {} c
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.staticAssert c' msg)]
    | .enumDecl ed =>
      let baseTy'? ← ed.baseTy.mapM fun bt => normalizeQualType curNs usings bt false
      let evalBaseTy ← match ed.baseTy with
        | some bt => normalizeQualType curNs usings bt true
        | none => pure (QualType.plain CppType.i32)
      let mut nextV? : Option Int := some 0
      let mut enumScope : PruneScope := {}
      let mut items' : List EnumItem := []
      let mut resolvedItems : List (String × Int) := []
      let enmPath? := ed.name.map fun enm => instFullPath curNs enm
      let itemTy : QualType := match enmPath? with
        | some (ep, eg) => if ed.isScoped then QualType.mkConst (.enumTag ep eg)
                           else { evalBaseTy with isConst := true }
        | none => { evalBaseTy with isConst := true }
      for it in ed.items do
        let (val'?, resV?) ← match it.val with
          | some ve =>
            let ve' ← prepareConstExpr curNs usings enumScope ve
            let evalRes : Except String Int ← try
              pure (.ok (← evalMonoConstInt curNs usings enumScope ve'))
            catch e => pure (.error e)
            match evalRes with
            | .ok v =>
              let stC ← get
              let scC := enumScope.toConstEvalScope stC curNs usings
              let nv := normalizeConstForTyCore scC.resolveAlias scC.lookupEnumBase evalBaseTy v
                (some (scC.lookupEnumBaseAt none))
              let lit := mkTypedConstExprCore scC.resolveAlias scC.lookupEnumBase evalBaseTy nv
                (some (scC.lookupEnumBaseAt none))
              pure (some lit, some nv)
            | .error _ => pure (some ve', none)
          | none =>
            match nextV? with
            | some v =>
              let stC ← get
              let scC := enumScope.toConstEvalScope stC curNs usings
              let nv := normalizeConstForTyCore scC.resolveAlias scC.lookupEnumBase evalBaseTy v
                (some (scC.lookupEnumBaseAt none))
              pure (none, some nv)
            | none => pure (none, none)
        match resV? with
        | some nv =>
          nextV? := some (nv + 1)
          enumScope := enumScope.addConst it.name itemTy nv
          resolvedItems := resolvedItems ++ [(it.name, nv)]
        | none => nextV? := none
        items' := items' ++ [{ it with val := val'? }]
      recordEnumDeltasInState curNs ed evalBaseTy itemTy resolvedItems false
      let (pCls, pFns) ← drainPending
      let ed' : EnumClassDecl := { ed with baseTy := baseTy'?, items := items' }
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.enumDecl ed')]
    | .constTable td =>
      let elemTy' ← normalizeQualType curNs usings td.elemTy false
      let lenE'? ← td.lenExpr.mapM (prepareConstExpr curNs usings {})
      let init' ← td.init.mapM (prepareConstExpr curNs usings {})
      let stC ← get
      let scC := stC.toConstEvalScope curNs usings
      let initLen := match td.strInit with
        | some s => s.utf8ByteSize + 1
        | none => init'.length
      let tblLen := match lenE'? with
        | some le =>
          match evalConstIntWithScopeTypedLocals scC curNs {} 1024 le with
          | .ok v => if v >= 0 then v.toNat else initLen
          | .error _ => initLen
        | none => initLen
      let tblTy := QualType.mkConst (.array { elemTy' with isConst := true } (some tblLen))
      recordConstTableTyInState curNs td.name tblTy
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.constTable {
        td with elemTy := elemTy', lenExpr := lenE'?, init := init'
      })]
    | .classDecl cd =>
      if cd.isForwardDecl then
        out := out ++ [wrapInScope curNs inExternC d]
      else
        let canon := manglePath (curNs ++ [cd.name])
        let (baseCls', bases', inheritBaseCtors', baseOldShort?) ←
          resolveClassBaseInMono curNs usings cd
        let stBase ← get
        let baseU := inheritBaseClassUsings stBase curNs usings baseCls'
        let (aliases', clsUsings0) ←
          normalizeClassAliasesInMono curNs baseU cd.typeAliases
        let outerNs := curNs ++ [cd.name]
        let (consts', nested', clsUsings, clsScope) ←
          monoClassConstsAndNested curNs outerNs cd.name canon clsUsings0 {}
            cd.consts cd.nestedDecls true
        let flds' ← normalizeClassFieldsInMono curNs clsUsings clsScope cd.name cd.fields
        let memberScope := clsScope.shadowFields flds'
        let prelimRoot : ClassDecl := {
          cd with
          bases := bases', baseClass := baseCls', baseTemplateArgs := none
          inheritBaseCtors := inheritBaseCtors'
          fields := flds', typeAliases := aliases', consts := consts', nestedDecls := nested'
        }
        modify fun s =>
          let s1 := {
            s with
            concreteClasses := s.concreteClasses.insert canon prelimRoot
            classDefUsings := s.classDefUsings.insert canon clsUsings
          }
          s1.registerClassLayoutInMono curNs clsUsings canon prelimRoot
        let sas' ← cd.staticAsserts.mapM fun (c, msg) => do
          pure (← prepareConstExpr curNs clsUsings clsScope c, msg)
        let mkMini (isC : Bool) (ps : List ParamDecl) (isSt : Bool := false) : MiniTypeEnv :=
          mkClassMiniEnv curNs cd.name cd.isUnion canon flds' isC ps isSt
        let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
          pure (nm, ← monoExpr curNs clsUsings (mkMini false []) e)
        let methods' ← cd.methods.mapM fun m =>
          monoMethodDecl curNs clsUsings memberScope
            (fun ps => mkMini m.isConst ps m.isStatic) m
        let cdCtors := match baseOldShort?, baseCls' with
          | some oldNm, some (_, bp) =>
            rewriteBaseInitIfRenamed oldNm (bp.getLastD oldNm) flds' cd.ctors
          | _, _ => cd.ctors
        let ctors' ← cdCtors.mapM fun c =>
          monoCtorDecl curNs clsUsings memberScope (mkMini false) c
        let dtor'? ← cd.dtor.mapM fun dt =>
          monoDtorDecl curNs clsUsings memberScope (mkMini false []) dt
        let assigns' ← cd.assignOps.mapM fun a =>
          monoAssignOpDecl curNs clsUsings memberScope (mkMini false) a
        let ops' ← cd.operators.mapM fun o =>
          monoOperatorDecl curNs clsUsings memberScope
            (fun ps => mkMini o.isConst ps o.isStatic) o
        let stAfter ← get
        let extraMs := stAfter.extraClassMethods.getD canon []
        let cd' : ClassDecl := {
          prelimRoot with
          fieldDefaults := fDefs', staticAsserts := sas', templateMethods := []
          methods := methods' ++ extraMs, ctors := ctors', dtor := dtor'?
          assignOps := assigns', operators := ops'
        }
        modify fun s =>
          let s1 := { s with concreteClasses := s.concreteClasses.insert canon cd' }
          s1.registerClassLayoutInMono curNs clsUsings canon cd'
        let (pCls, pFns) ← drainPending
        let fwd? : List CppDecl :=
          if pCls.isEmpty then []
          else [wrapInScope curNs inExternC (.classDecl {
            name := cd.name, isClass := cd.isClass, isUnion := cd.isUnion, isForwardDecl := true
          })]
        out := out ++ fwd? ++ pCls ++ [wrapInScope curNs inExternC (.classDecl cd')] ++ pFns
    | .fnDecl fd =>
      let effUsings := match fd.qualClass with
        | some qc => outOfLineClassUsings st curNs usings qc
        | none => usings
      let initScope : PruneScope := match fd.qualClass with
        | some qc => classPruneScopeAt st curNs effUsings qc
        | none => {}
      let defMini : MiniTypeEnv := match fd.qualClass with
        | some qc =>
          { enclosingClass? :=
              resolveClassNameCanon? st curNs effUsings (QualType.plain (.named qc false)) }
        | none => {}
      let retTy' ← normalizeQualType curNs effUsings fd.retTy false maxAliasDepth initScope
      let (params', bodyScope) ←
        normalizeParamsInMono curNs effUsings initScope defMini fd.params
      let stNow ← get
      let initMini := match fd.qualClass with
        | some qc =>
          mkOutOfLineMiniEnv stNow curNs effUsings qc fd.isStatic fd.isConstMethod params'
        | none =>
          {
            locals := params'.foldl (fun m p =>
              match p.name with | some nm => m.insert nm p.ty | none => m) {}
            memBacked := mkMemBackedSet params'
          }
      let body'? ← fd.body.mapM fun ss => do
        let (ssP, _, _) ← pruneIfConstexprStmtList curNs effUsings bodyScope ss
        let (ssM, _, _) ← monoStmtList curNs effUsings initMini ssP
        pure ssM
      let (pCls, pFns) ← drainPending
      let fd' : FnDecl := { fd with retTy := retTy', params := params', body := body'? }
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.fnDecl fd')]
    | .operatorDecl od =>
      let effUsings := match od.qualClass with
        | some qc => outOfLineClassUsings st curNs usings qc
        | none => usings
      let stNow ← get
      let (mkMini, cScope) := match od.qualClass with
        | some qc =>
          (mkOutOfLineMiniEnv stNow curNs effUsings qc od.isStatic od.isConst,
           classPruneScopeAt stNow curNs effUsings qc)
        | none =>
          (fun ps => {
            locals := ps.foldl (fun m p =>
              match p.name with | some nm => m.insert nm p.ty | none => m) {}
            memBacked := mkMemBackedSet ps
          }, {})
      let od' ← monoOperatorDecl curNs effUsings cScope mkMini od
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.operatorDecl od')]
    | .outOfLineCtor qc c =>
      let effUsings := outOfLineClassUsings st curNs usings qc
      let stNow ← get
      let cScope := classPruneScopeAt stNow curNs effUsings qc
      let c' ← monoCtorDecl curNs effUsings cScope
        (mkOutOfLineMiniEnv stNow curNs effUsings qc false false) c
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineCtor qc c')]
    | .outOfLineDtor qc dt =>
      let effUsings := outOfLineClassUsings st curNs usings qc
      let stNow ← get
      let cScope := classPruneScopeAt stNow curNs effUsings qc
      let dt' ← monoDtorDecl curNs effUsings cScope
        (mkOutOfLineMiniEnv stNow curNs effUsings qc false false []) dt
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineDtor qc dt')]
    | .outOfLineAssignOp qc a =>
      let effUsings := outOfLineClassUsings st curNs usings qc
      let stNow ← get
      let cScope := classPruneScopeAt stNow curNs effUsings qc
      let a' ← monoAssignOpDecl curNs effUsings cScope
        (mkOutOfLineMiniEnv stNow curNs effUsings qc false false) a
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineAssignOp qc a')]
    | other =>
      out := out ++ [wrapInScope curNs inExternC other]
  pure out

/-- Pass 0.6 entry point: monomorphize all user-defined class, function, member, and alias
templates (including explicit/partial specializations, variadic packs, fold expressions,
lazy class methods, and intrinsic C++17 type traits), and erase all template AST nodes. -/
def monomorphizeTemplates (unit : CppUnit) : Except String CppUnit := do
  if !unit.decls.any declNeedsMono then
    return unit
  let run : MonoM CppUnit := do
    collectDeclsPhase1 [] unit.decls
    let decls1 ← monoRootDecls [] false unit.decls
    let (remCls, remFns) ← drainPending
    let st ← get
    let allDecls := attachLateMemberMethods st st.extraClassMethods [] (decls1 ++ remCls ++ remFns)
    pure { decls := allDecls }
  let (outUnit, _) ← run.run {}
  pure outUnit

end LeanQbe.T.Frontend.C0.Cpp
