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

/-! ## Phase 1: Collect Template Definitions, Specializations & Definition-Site Scopes -/

private partial def collectDeclsPhase1 (curNs : List String) (decls : List CppDecl) :
    MonoM Unit := do
  for d in decls do
    let nsKey := manglePath curNs
    let st ← get
    let curUsings := activeUsingsAt st curNs
    match d with
    | .namespaceDecl p inner => collectDeclsPhase1 (curNs ++ p) inner
    | .externCDecl inner => collectDeclsPhase1 curNs inner
    | .usingDecl u =>
      let prevU := st.nsUsings.getD nsKey {}
      match u with
      | .namespaceDirective path _ =>
        let u' := {
          prevU with
          usingNamespaces :=
            if prevU.usingNamespaces.contains path then prevU.usingNamespaces
            else prevU.usingNamespaces ++ [path]
        }
        modify fun s => { s with nsUsings := s.nsUsings.insert nsKey u' }
      | .symbolImport path _ =>
        if let some shortNm := path.getLast? then
          let u' := { prevU with symbolImports := prevU.symbolImports.insert shortNm path }
          modify fun s => { s with nsUsings := s.nsUsings.insert nsKey u' }
      | .typeAlias alias tgt =>
        let canon := manglePath (curNs ++ [alias])
        modify fun s => {
          s with
          nsAliases := insertNsMap s.nsAliases nsKey alias (curNs, tgt)
          constEnv := {
            s.constEnv with
            typeAliases := s.constEnv.typeAliases.insert alias tgt |>.insert canon tgt
          }
        }
    | .typedefDecl alias tgt =>
      let canon := manglePath (curNs ++ [alias])
      modify fun s => {
        s with
        nsAliases := insertNsMap s.nsAliases nsKey alias (curNs, tgt)
        constEnv := {
          s.constEnv with
          typeAliases := s.constEnv.typeAliases.insert alias tgt |>.insert canon tgt
        }
      }
    | .enumDecl ed => collectPhase1Enum curNs nsKey ed
    | .constexprDecl cd => collectPhase1Constexpr curNs curUsings nsKey cd
    | .constTable td => collectPhase1ConstTable curNs curUsings nsKey td
    | .classDecl cd => collectPhase1Class curNs curUsings nsKey cd
    | .fnDecl fd => collectPhase1Fn curNs curUsings nsKey fd
    | .templateClassDecl tparams specArgs? cd =>
      collectPhase1TemplateClass curNs curUsings nsKey tparams specArgs? cd
    | .templateAliasDecl tparams alias tgt =>
      if tparams.isEmpty then
        throw s!"alias template '{alias}' cannot have an empty template parameter list"
      MonadExcept.ofExcept (validateTemplateParams alias tparams true true true)
      let canon := manglePath (curNs ++ [alias])
      let atd : AliasTemplateDef := {
        canonPath := canon, rawName := alias, defNs := curNs, defUsings := curUsings
        params := tparams, target := tgt
      }
      modify fun s => {
        s with
        aliasTmpls := s.aliasTmpls.insert canon atd
        nsAliasTmpls := insertNsMap s.nsAliasTmpls nsKey alias canon
      }
    | .templateFnDecl tparams specArgs? fd =>
      collectPhase1TemplateFn curNs curUsings nsKey tparams specArgs? fd
    | .templateOutOfLineCtor tparams qc clsArgs ctor =>
      let ent : OutOfLineTmplCtor := {
        params := tparams, clsArgs, ctor, defNs := curNs, defUsings := curUsings
      }
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs
        (fun td => { td with oolCtors := td.oolCtors ++ [ent] })
        (fun sp => { sp with oolCtors := sp.oolCtors ++ [ent] })
    | .templateOutOfLineDtor tparams qc clsArgs dtor =>
      let ent : OutOfLineTmplDtor := {
        params := tparams, clsArgs, dtor, defNs := curNs, defUsings := curUsings
      }
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs
        (fun td => { td with oolDtors := td.oolDtors ++ [ent] })
        (fun sp => { sp with oolDtors := sp.oolDtors ++ [ent] })
    | .templateOutOfLineAssignOp tparams qc clsArgs aop =>
      let ent : OutOfLineTmplAssign := {
        params := tparams, clsArgs, aop, defNs := curNs, defUsings := curUsings
      }
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs
        (fun td => { td with oolAssigns := td.oolAssigns ++ [ent] })
        (fun sp => { sp with oolAssigns := sp.oolAssigns ++ [ent] })
    | .templateOperatorDecl tparams classArgs? od =>
      if let (some qc, some cArgs) := (od.qualClass, classArgs?) then
        let ent : OutOfLineTmplOp := {
          params := tparams, clsArgs := cArgs, od, defNs := curNs, defUsings := curUsings
        }
        attachOutOfLineToClass curNs curUsings qc tparams cArgs
          (fun td => { td with oolOps := td.oolOps ++ [ent] })
          (fun sp => { sp with oolOps := sp.oolOps ++ [ent] })
      else
        throw "free template operator overloads are not yet supported in C++0"
    | .templateExplicitInst _ _ _ _ => pure ()
    | _ => pure ()

/-! ## Phase 2: Normalization, Specialization Selection, Lazy Methods & Worklist -/

/-- Selected implementation of a class template instantiation (explicit spec, partial spec,
or primary template). -/
private structure SelectedClassImpl where
  cd : ClassDecl
  defNs : List String
  defUsings : ScopeUsings
  substEnv : SubstEnv
  oolMethods : List OutOfLineTmplMethod
  oolCtors : List OutOfLineTmplCtor
  oolDtors : List OutOfLineTmplDtor
  oolAssigns : List OutOfLineTmplAssign
  oolOps : List OutOfLineTmplOp
  oolBindMode : Bool -- true => use `substEnv` directly for out-of-line defs (spec); false => args

private def buildOolSubstEnv (sel : SelectedClassImpl)
    (canonArgs : List CanonTemplateArg) (selfInfo : String × List String × Bool)
    (oolParams : List TemplateParam) (oolClsArgs : List TemplateArg) : MonoM SubstEnv := do
  if !sel.oolBindMode then
    return buildSubstEnvFromArgs oolParams canonArgs (some selfInfo)
  if oolParams.isEmpty then
    return sel.substEnv
  let st ← get
  let resolveTmpl (p : List String) (isG : Bool) : Option String :=
    lookupInNsTable st.nsClassTmpls sel.defNs sel.defUsings p isG
  let expAlias := expandAliasAppInDeduce st sel.defNs sel.defUsings
  let binds ← MonadExcept.ofExcept (matchClassPartialSpec st.mangleReg.instOrigin resolveTmpl
    st.constEnv oolParams oolClsArgs canonArgs expAlias)
  pure (buildSubstEnvFromBinds binds (some selfInfo))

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
      (extraLocs : Std.HashMap String (QualType × Int)) (e : CppExpr) : MonoM ConstInt := do
    let e' ← prepareConstExpr curNs usings extraLocs e
    let st ← get
    MonadExcept.ofExcept (evalConstTypedWithTypedLocals st.constEnv extraLocs 2048 e')

  private partial def evalMonoConstInt (curNs : List String) (usings : ScopeUsings)
      (extraLocs : Std.HashMap String (QualType × Int)) (e : CppExpr) : MonoM Int := do
    pure (← evalMonoConstTyped curNs usings extraLocs e).val

  private partial def prepareConstExpr (curNs : List String) (usings : ScopeUsings)
      (extraLocs : Std.HashMap String (QualType × Int) := {}) (e : CppExpr) : MonoM CppExpr := do
    let cMini := miniEnvOfConstLocs extraLocs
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
    | .call fnPath isG args =>
      let args' ← args.mapM (prepareConstExpr curNs usings extraLocs)
      let st ← get
      if fnPath.length >= 2 then
        let clsPath := fnPath.dropLast
        let mNm := fnPath.getLast!
        let clsCanon? :=
          if st.lazyClassMethods.contains (manglePath clsPath) then some (manglePath clsPath)
          else lookupInNsTable st.nsClasses curNs usings clsPath isG
        if let some cc := clsCanon? then
          ensureLazyClassMethod cc mNm
      let st1 ← get
      if let some fnCanon := lookupInNsTable st1.nsFnTmpls curNs usings fnPath isG then
        let hasExactConcrete := match lookupInNsTable st1.nsFns curNs usings fnPath isG with
          | some cCanon =>
            (st1.concreteFns.getD cCanon []).any fun fd =>
              args'.length <= fd.params.length &&
              (fd.params.drop args'.length).all (·.defaultVal.isSome)
          | none => false
        if !hasExactConcrete then
          let cands := st1.fnTmpls.getD fnCanon []
          let argTys := args'.map (inferMiniExprTy st1 curNs usings cMini)
          let argLVals := args'.map (exprIsLValMini st1 curNs usings cMini)
          let (fNs, fLocal) ←
            selectAndInstantiateFnTemplate curNs usings cands [] argTys argLVals
          let (fp, fg) := instFullPath fNs fLocal
          return .call fp fg args'
      pure (.call fnPath isG args')
    | other =>
      AstMap.mapExprTypesAndChildrenM
        (fun ty => normalizeQualType curNs usings ty true)
        (prepareConstExpr curNs usings extraLocs) other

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
    let mut env : SubstEnv := {}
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
            let defSub ← MonadExcept.ofExcept (substQualType env defTyRaw)
            let defNorm ← normalizeQualType tmplNs tmplUsings defSub true
            canonArgs := canonArgs ++ [.typeArg defNorm]
            env := { env with typeMap := env.typeMap.insert nm defNorm }
          | none =>
            throw s!"too few template arguments for '{label}' (missing '{nm}')"
      | .nonTypeParam ptyRaw nm defVal? =>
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
          let normV := normalizeConstForTy st2.constEnv pty rawV
          canonArgs := canonArgs ++ [.valArg pty normV]
          env := { env with valMap := env.valMap.insert nm (pty, normV) }
        | .typeArg _ :: _ =>
          throw s!"non-type template parameter '{nm}' of '{label}' expects a value, got a type"
        | .packExpandType _ :: _ | .packExpandExpr _ :: _ =>
          throw s!"unexpanded pack argument '...' in instantiation of '{label}'"
        | [] =>
          match defVal? with
          | some defERaw =>
            let defESub ← MonadExcept.ofExcept (substExpr env defERaw)
            let rawV ← evalMonoConstInt tmplNs tmplUsings {} defESub
            let st2 ← get
            let normV := normalizeConstForTy st2.constEnv pty rawV
            canonArgs := canonArgs ++ [.valArg pty normV]
            env := { env with valMap := env.valMap.insert nm (pty, normV) }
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
            let normV := normalizeConstForTy st2.constEnv pty rawV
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

  /-- Normalize a `QualType`: erases all `.templateApp`, `.arrayExpr`, `.inplaceVectorExpr`,
  and when `expandAliases := true` resolves `using`/`typedef` aliases to canonical form. -/
  private partial def normalizeQualType (curNs : List String) (usings : ScopeUsings)
      (qt : QualType) (expandAliases : Bool := false) (aliasFuel : Nat := maxAliasDepth) :
      MonoM QualType := do
    if aliasFuel == 0 then
      throw s!"cyclic alias template or typedef while resolving {repr qt}"
    match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .auto | .nullptrTy => pure qt
    | .ptr e =>
      pure { ty := .ptr (← normalizeQualType curNs usings e expandAliases aliasFuel)
             isConst := qt.isConst }
    | .ref e =>
      pure (mkRefCollapsed false (← normalizeQualType curNs usings e expandAliases aliasFuel))
    | .rvalRef e =>
      pure (mkRefCollapsed true (← normalizeQualType curNs usings e expandAliases aliasFuel))
    | .array e len? =>
      pure { ty := .array (← normalizeQualType curNs usings e expandAliases aliasFuel) len?
             isConst := qt.isConst }
    | .arrayExpr e lenE =>
      let e' ← normalizeQualType curNs usings e expandAliases aliasFuel
      let v ← evalMonoConstInt curNs usings {} lenE
      if v < 0 then
        throw s!"negative array dimension ({v}) after template instantiation"
      pure { ty := .array e' (some v.toNat), isConst := qt.isConst }
    | .inplaceVector e cap =>
      pure { ty := .inplaceVector (← normalizeQualType curNs usings e expandAliases aliasFuel) cap
             isConst := qt.isConst }
    | .inplaceVectorExpr e capE =>
      let e' ← normalizeQualType curNs usings e expandAliases aliasFuel
      let v ← evalMonoConstInt curNs usings {} capE
      if v < 0 then
        throw s!"negative InplaceVector capacity ({v}) after template instantiation"
      pure { ty := .inplaceVector e' v.toNat, isConst := qt.isConst }
    | .tuple ts =>
      let ts' ← ts.mapM fun t => normalizeQualType curNs usings t expandAliases aliasFuel
      pure { ty := .tuple ts', isConst := qt.isConst }
    | .optional e =>
      pure { ty := .optional (← normalizeQualType curNs usings e expandAliases aliasFuel)
             isConst := qt.isConst }
    | .expected o er =>
      let o' ← normalizeQualType curNs usings o expandAliases aliasFuel
      let er' ← normalizeQualType curNs usings er expandAliases aliasFuel
      pure { ty := .expected o' er', isConst := qt.isConst }
    | .span e =>
      pure { ty := .span (← normalizeQualType curNs usings e expandAliases aliasFuel)
             isConst := qt.isConst }
    | .uniquePtr e =>
      pure { ty := .uniquePtr (← normalizeQualType curNs usings e expandAliases aliasFuel)
             isConst := qt.isConst }
    | .boringArray e =>
      pure { ty := .boringArray (← normalizeQualType curNs usings e expandAliases aliasFuel)
             isConst := qt.isConst }
    | .fnPtr ret ps =>
      let ret' ← normalizeQualType curNs usings ret expandAliases aliasFuel
      let ps' ← ps.mapM fun p => normalizeQualType curNs usings p expandAliases aliasFuel
      pure { ty := .fnPtr ret' ps', isConst := qt.isConst }
    | .anonAggregate isU flds =>
      let flds' ← flds.mapM fun f => do
        let ty' ← normalizeQualType curNs usings f.ty expandAliases aliasFuel
        let bw'? ← match f.bitWidth, f.bitWidthExpr with
          | some w, _ => pure (some w)
          | none, some we =>
            let v ← evalMonoConstInt curNs usings {} we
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
        let env := buildSubstEnvFromArgs atd.params canonArgs
        let subTarget ← MonadExcept.ofExcept (substQualType env atd.target)
        let normTarget ← normalizeQualType atd.defNs atd.defUsings subTarget
          expandAliases (aliasFuel - 1)
        let withTail : QualType ←
          if tail.isEmpty then pure (composeQual qt.isConst normTarget)
          else match normTarget.ty with
            | .structTag p g | .named p g | .unionTag p g =>
              pure { ty := .named (p ++ tail) g, isConst := qt.isConst }
            | other =>
              throw (s!"cannot access nested member '::{String.intercalate "::" tail}' " ++
                s!"on alias template result {repr other}")
        return withTail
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
          return { ty := .named (fp ++ tail) fg, isConst := qt.isConst }
      throw s!"unknown class or alias template '{String.intercalate "::" path}'"
    | .named path isG =>
      if expandAliases then
        if !isG && path.length == 1 then
          if let some tgt := usings.typeAliases.get? path.head! then
            if tgt.ty != qt.ty then
              let resolved ← normalizeQualType curNs usings tgt true (aliasFuel - 1)
              return composeQual qt.isConst resolved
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
          return { ty := .enumTag [enmCanon] false, isConst := qt.isConst }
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
          return { ty := .enumTag [enmCanon] false, isConst := qt.isConst }
      pure qt

  /-- Immediate instantiation-time `if constexpr` dead-branch pruning & `static_assert` checking
  BEFORE scanning instantiated bodies for nested instantiations. -/
  private partial def pruneIfConstexprStmtList (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (stmts : List CppStmt) :
      MonoM (List CppStmt × Std.HashMap String (QualType × Int)) := do
    let mut locs := constLocs
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next) ← pruneIfConstexprStmt curNs usings locs s
      locs := next
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, locs)

  private partial def pruneIfConstexprStmt (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (s : CppStmt) :
      MonoM (CppStmt × Std.HashMap String (QualType × Int)) := do
    match s with
    | .empty => pure (.empty, constLocs)
    | .block ss =>
      let (ss', _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      pure (.block ss', constLocs)
    | .ifConstexprStmt cond thn els? =>
      let vc ← evalMonoConstInt curNs usings constLocs cond
      if vc != 0 then
        let (thn', _) ← pruneIfConstexprStmt curNs usings constLocs thn
        pure (wrapScopedBranch thn', constLocs)
      else match els? with
        | some els =>
          let (els', _) ← pruneIfConstexprStmt curNs usings constLocs els
          pure (wrapScopedBranch els', constLocs)
        | none => pure (.empty, constLocs)
    | .staticAssertStmt cond msg =>
      let vc ← evalMonoConstInt curNs usings constLocs cond
      if vc == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.staticAssertStmt (.intLit 1 .none true) msg, constLocs)
    | .decl ty nm (.expr e) =>
      if ty.isConst then
        let res? ← try
          let rty ← normalizeQualType curNs usings ty true
          let c ← evalMonoConstTyped curNs usings constLocs e
          let st ← get
          pure (some (rty, normalizeConstForTy st.constEnv rty c.val))
        catch _ => pure none
        if let some tv := res? then
          return (s, constLocs.insert nm tv)
      pure (s, constLocs.erase nm)
    | .autoDecl ty nm e =>
      if ty.isConst && ty.ty == .auto then
        let res? ← try
          let c ← evalMonoConstTyped curNs usings constLocs e
          let st ← get
          let infTy := (inferMiniExprTy st curNs usings (miniEnvOfConstLocs constLocs) e).getD
            (qualTypeOfConstInt c)
          pure (some (infTy, c.val))
        catch _ => pure none
        if let some tv := res? then
          return (s, constLocs.insert nm tv)
      pure (s, constLocs.erase nm)
    | .decl _ nm _ | .ctorDecl _ nm _ => pure (s, constLocs.erase nm)
    | .ifStmt c t e? =>
      let (t', _) ← pruneIfConstexprStmt curNs usings constLocs t
      let e'? ← match e? with
        | some els => let (ep, _) ← pruneIfConstexprStmt curNs usings constLocs els; pure (some ep)
        | none => pure none
      pure (.ifStmt c t' e'?, constLocs)
    | .whileStmt c b =>
      let (b', _) ← pruneIfConstexprStmt curNs usings constLocs b
      pure (.whileStmt c b', constLocs)
    | .doWhileStmt b c =>
      let (b', _) ← pruneIfConstexprStmt curNs usings constLocs b
      pure (.doWhileStmt b' c, constLocs)
    | .forStmt i? c? st? b =>
      let (i'?, forLocs) ← match i? with
        | some (.block ss) =>
          let (ss', l') ← pruneIfConstexprStmtList curNs usings constLocs ss
          pure (some (.block ss'), l')
        | some i =>
          let (ip, l') ← pruneIfConstexprStmt curNs usings constLocs i
          pure (some ip, l')
        | none => pure (none, constLocs)
      let st'? ← match st? with
        | some stS => let (sp, _) ← pruneIfConstexprStmt curNs usings forLocs stS; pure (some sp)
        | none => pure none
      let (b', _) ← pruneIfConstexprStmt curNs usings forLocs b
      pure (.forStmt i'? c? st'? b', constLocs)
    | .rangeFor ty v r b =>
      let (b', _) ← pruneIfConstexprStmt curNs usings (constLocs.erase v) b
      pure (.rangeFor ty v r b', constLocs)
    | .switchStmt sc arms =>
      let arms' ← arms.mapM fun a => do
        let (bd', _) ← pruneIfConstexprStmtList curNs usings constLocs a.body
        pure { a with body := bd' }
      pure (.switchStmt sc arms', constLocs)
    | .labelStmt lbl inner =>
      let (inner', next) ← pruneIfConstexprStmt curNs usings constLocs inner
      pure (.labelStmt lbl inner', next)
    | other => pure (other, constLocs)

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
      return {
        cd := es.cd, defNs := es.defNs, defUsings := es.defUsings
        substEnv := { selfClass? := some selfInfo }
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
          (expandAliasAppInDeduce st ps.defNs ps.defUsings) with
      | .ok binds => partialHits := partialHits ++ [(ps, binds)]
      | .error _ => pure ()
    let partialDefined := partialHits.filter fun (ps, _) => !ps.cd.isForwardDecl
    let partialPool := if partialDefined.isEmpty then partialHits else partialDefined
    match partialPool with
    | [] =>
      -- 3. Primary template fallback
      return {
        cd := td.cd, defNs := td.defNs, defUsings := td.defUsings
        substEnv := buildSubstEnvFromArgs td.params canonArgs (some selfInfo)
        oolMethods := td.oolMethods, oolCtors := td.oolCtors, oolDtors := td.oolDtors
        oolAssigns := td.oolAssigns, oolOps := td.oolOps, oolBindMode := false
      }
    | [(ps, binds)] =>
      return {
        cd := ps.cd, defNs := ps.defNs, defUsings := ps.defUsings
        substEnv := buildSubstEnvFromBinds binds (some selfInfo)
        oolMethods := ps.oolMethods, oolCtors := ps.oolCtors, oolDtors := ps.oolDtors
        oolAssigns := ps.oolAssigns, oolOps := ps.oolOps, oolBindMode := true
      }
    | _ =>
      let winners := partialPool.filter fun (psA, _) =>
        let qA := psA.specArgs.map
          (qualPatternArg st psA.defNs psA.defUsings (tparamNameSet psA.params))
        partialPool.all fun (psB, _) =>
          let qB := psB.specArgs.map
            (qualPatternArg st psB.defNs psB.defUsings (tparamNameSet psB.params))
          (psA.specArgs == psB.specArgs && psA.params == psB.params) ||
          isMoreSpecializedClassSpec st.mangleReg.instOrigin
            (resolveTmpl psA.defNs psA.defUsings) st.constEnv
            psA.params qA psB.params qB (expandAliasAppInDeduce st psA.defNs psA.defUsings)
      match winners with
      | [(psW, bindsW)] =>
        return {
          cd := psW.cd, defNs := psW.defNs, defUsings := psW.defUsings
          substEnv := buildSubstEnvFromBinds bindsW (some selfInfo)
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
            ent.clsFields isC ps
        let mdFinal ← monoMethodDecl ent.clsDefNs ent.clsDefUsings ent.clsConstLocs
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
    if let some cd := lookupClassDeclAny? st1 clsCanon then
      if let some (bIsG, bPath) := cd.baseClass then
        let cNs := st1.concreteClassNs.getD clsCanon []
        let cU := activeUsingsAt st1 cNs
        let baseCanon? :=
          if st1.lazyClassMethods.contains (manglePath bPath) then some (manglePath bPath)
          else lookupInNsTable st1.nsClasses cNs cU bPath bIsG
        if let some bc := baseCanon? then
          if bc != clsCanon then
            ensureLazyClassMethod bc methName

  /-- Force instantiation of all lazy methods on `clsCanon` (for `template struct Foo<...>;`). -/
  private partial def forceAllLazyClassMethods (clsCanon : String) : MonoM Unit := do
    let st ← get
    let entries := st.lazyClassMethods.getD clsCanon []
    for ent in entries do
      ensureLazyClassMethod clsCanon ent.md.name

  /-- Instantiate a class template `td` at canonical `canonArgs`, selecting the best explicit
  or partial specialization (or primary), registering lazy regular methods, and emitting the
  monomorphized `ClassDecl` in topological order. -/
  private partial def instantiateClassTemplate (td : ClassTemplateDef)
      (canonArgs : List CanonTemplateArg) : MonoM (List String × String × Bool) := do
    let localName := mangleTemplateInst td.rawName canonArgs
    let canonName := manglePath (td.defNs ++ [localName])
    let st0 ← get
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
    let reg' ← MonadExcept.ofExcept
      (st0.mangleReg.checkAndRecord canonName td.canonPath canonArgs true)
    modify fun s => {
      s with
      mangleReg := reg'
      inProgress := s.inProgress.insert canonName
      instStack := ppInstantiation td.canonPath canonArgs :: s.instStack
      totalInsts := s.totalInsts + 1
      nsClasses := insertNsMap s.nsClasses (manglePath td.defNs) localName canonName
      concreteClassNs := s.concreteClassNs.insert canonName td.defNs
    }
    let cdSub ← MonadExcept.ofExcept (substClassDecl sel.substEnv localName sel.cd)
    -- Resolve base class template args if any
    let (baseCls', baseTArgs') ← match cdSub.baseClass, cdSub.baseTemplateArgs with
      | some (bIsG, bPath), some bTArgs =>
        let (bp, bg) ← resolveTemplateClassApp sel.defNs sel.defUsings bPath bIsG bTArgs
        pure (some (bg, bp), none)
      | bc, _ => pure (bc, none)
    let bases' := match cdSub.bases, baseCls' with
      | b0 :: rest, some (bg, bp) => { b0 with isGlobal := bg, basePath := bp } :: rest
      | bs, _ => bs
    -- Normalize class typeAliases, nestedDecls, and static constexprs
    let mut clsUsings := sel.defUsings
    let mut normAliases : List (String × QualType) := []
    for (anm, aty) in cdSub.typeAliases do
      let nty ← normalizeQualType sel.defNs clsUsings aty false
      normAliases := normAliases ++ [(anm, nty)]
      clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert anm nty }
    let mut clsConstLocs : Std.HashMap String (QualType × Int) := {}
    let mut normConsts : List ConstexprDecl := []
    let mut deferredConsts : List ConstexprDecl := []
    for c in cdSub.consts do
      let cty ← normalizeQualType sel.defNs clsUsings c.ty false
      let cRes? ← try
        let cInit ← prepareConstExpr sel.defNs clsUsings clsConstLocs c.init
        let v ← evalMonoConstInt sel.defNs clsUsings clsConstLocs cInit
        pure (some v)
      catch _ => pure none
      match cRes? with
      | some v =>
        let stC ← get
        let nv := normalizeConstForTy stC.constEnv cty v
        clsConstLocs := clsConstLocs.insert c.name (cty, nv)
        let litE := mkTypedConstExpr stC.constEnv cty nv
        normConsts := normConsts ++ [{ c with ty := cty, init := litE }]
        modify fun s => {
          s with
          constEnv := {
            s.constEnv with
            consts := s.constEnv.consts.insert s!"{canonName}::{c.name}" nv
              |>.insert s!"{canonName}__{c.name}" nv |>.insert s!"{localName}::{c.name}" nv
            constTys := s.constEnv.constTys.insert s!"{canonName}::{c.name}" cty
              |>.insert s!"{localName}::{c.name}" cty
          }
        }
      | none => deferredConsts := deferredConsts ++ [{ c with ty := cty }]
    -- Normalize nested declarations early so nested struct layouts work in sizeof/fields/methods
    let outerNs := td.defNs ++ [localName]
    let mut normNested : List CppDecl := []
    for nd in cdSub.nestedDecls do
      let (nd', clsUsings') ← monoNestedDecl outerNs clsUsings clsConstLocs nd
      normNested := normNested ++ [nd']
      clsUsings := clsUsings'
    for c in deferredConsts do
      let cInit ← prepareConstExpr sel.defNs clsUsings clsConstLocs c.init
      let v ← evalMonoConstInt sel.defNs clsUsings clsConstLocs cInit
      let stC ← get
      let nv := normalizeConstForTy stC.constEnv c.ty v
      clsConstLocs := clsConstLocs.insert c.name (c.ty, nv)
      let litE := mkTypedConstExpr stC.constEnv c.ty nv
      normConsts := normConsts ++ [{ c with init := litE }]
      modify fun s => {
        s with
        constEnv := {
          s.constEnv with
          consts := s.constEnv.consts.insert s!"{canonName}::{c.name}" nv
            |>.insert s!"{canonName}__{c.name}" nv |>.insert s!"{localName}::{c.name}" nv
          constTys := s.constEnv.constTys.insert s!"{canonName}::{c.name}" c.ty
            |>.insert s!"{localName}::{c.name}" c.ty
        }
      }
    -- Check class-body `static_assert`s immediately
    for (saCond, saMsg) in cdSub.staticAsserts do
      let vc ← evalMonoConstInt sel.defNs clsUsings clsConstLocs saCond
      if vc == 0 then
        throw s!"static assertion failed in '{ppInstantiation td.canonPath canonArgs}': \"{saMsg}\""
    -- Normalize fields (resolving deferred arrayExpr/inplaceVectorExpr/bitWidthExpr)
    let normFields ← cdSub.fields.mapM fun f => do
      let fty ← normalizeQualType sel.defNs clsUsings f.ty false
      let bw'? ← match f.bitWidth, f.bitWidthExpr with
        | some w, _ => pure (some w)
        | none, some we =>
          let v ← evalMonoConstInt sel.defNs clsUsings clsConstLocs we
          if v < 0 then throw s!"negative bitfield width ({v}) in '{canonName}'"
          pure (some v.toNat)
        | none, none => pure none
      pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }
    -- Merge out-of-line methods into method table and split into deleted vs lazy methods
    let selfInfo := (td.rawName, fp, sel.cd.isUnion)
    let mut mergedMethods := cdSub.methods
    for om in sel.oolMethods do
      let oEnv ← buildOolSubstEnv sel canonArgs selfInfo om.params om.clsArgs
      let fdSub ← MonadExcept.ofExcept (substFnDecl oEnv om.fd)
      mergedMethods := mergeOutOfLineMethod mergedMethods fdSub
    let deletedMethods := mergedMethods.filter (·.isDeleted)
    let lazyEntries : List LazyMethodEntry := (mergedMethods.filter (!·.isDeleted)).map fun m => {
      clsCanon := canonName, clsDefNs := td.defNs, clsDefUsings := clsUsings
      clsLocalName := localName, clsIsUnion := sel.cd.isUnion
      clsConstLocs, clsFields := normFields, md := m
    }
    -- Register preliminary concrete ClassDecl + layout + lazy methods BEFORE processing ctors/ops!
    let prelimCd : ClassDecl := {
      cdSub with
      bases := bases', baseClass := baseCls', baseTemplateArgs := baseTArgs'
      fields := normFields, typeAliases := normAliases, consts := normConsts
      nestedDecls := normNested
      methods := deletedMethods, staticAsserts := [], templateMethods := []
    }
    modify fun s => {
      s with
      emittedClassDecls := s.emittedClassDecls.insert canonName prelimCd
      constEnv := s.constEnv.registerClassLayout canonName prelimCd
      lazyClassMethods := s.lazyClassMethods.insert canonName lazyEntries
    }
    if !cdSub.templateMethods.isEmpty then
      let ents := buildMemberTmplEntries canonName td.defNs clsUsings localName clsConstLocs
        cdSub.templateMethods
      modify fun s => { s with classTmplMethods := s.classTmplMethods.insert canonName ents }
    let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
      mkClassMiniEnv td.defNs localName sel.cd.isUnion canonName normFields isC ps
    let normFieldDefaults ← cdSub.fieldDefaults.mapM fun (nm, e) => do
      pure (nm, ← monoExpr sel.defNs clsUsings (mkMini false []) e)
    let normCtors ← cdSub.ctors.mapM fun c =>
      monoCtorDecl sel.defNs clsUsings clsConstLocs (mkMini false) c
    let normDtor? ← cdSub.dtor.mapM fun dt =>
      monoDtorDecl sel.defNs clsUsings clsConstLocs (mkMini false []) dt
    let normAssigns ← cdSub.assignOps.mapM fun a =>
      monoAssignOpDecl sel.defNs clsUsings clsConstLocs (mkMini false) a
    let normOps ← cdSub.operators.mapM fun o =>
      monoOperatorDecl sel.defNs clsUsings clsConstLocs (mkMini o.isConst) o
    -- Instantiate attached out-of-line ctors, dtors, assignOps, and operators
    let mut oolDecls : List (List String × CppDecl) := []
    for oc in sel.oolCtors do
      let oEnv ← buildOolSubstEnv sel canonArgs selfInfo oc.params oc.clsArgs
      let cSub ← MonadExcept.ofExcept (substCtorDecl oEnv localName oc.ctor)
      let cFinal ← monoCtorDecl oc.defNs clsUsings clsConstLocs (mkMini false) cSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineCtor [localName] cFinal)]
    for odt in sel.oolDtors do
      let oEnv ← buildOolSubstEnv sel canonArgs selfInfo odt.params odt.clsArgs
      let dSub ← MonadExcept.ofExcept (substDtorDecl oEnv localName odt.dtor)
      let dFinal ← monoDtorDecl odt.defNs clsUsings clsConstLocs (mkMini false []) dSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineDtor [localName] dFinal)]
    for oa in sel.oolAssigns do
      let oEnv ← buildOolSubstEnv sel canonArgs selfInfo oa.params oa.clsArgs
      let aSub ← MonadExcept.ofExcept (substAssignOpDecl oEnv localName oa.aop)
      let aFinal ← monoAssignOpDecl oa.defNs clsUsings clsConstLocs (mkMini false) aSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineAssignOp [localName] aFinal)]
    for oop in sel.oolOps do
      let oEnv ← buildOolSubstEnv sel canonArgs selfInfo oop.params oop.clsArgs
      let opSub ← MonadExcept.ofExcept (substOperatorDecl oEnv oop.od)
      let opFinal ←
        monoOperatorDecl oop.defNs clsUsings clsConstLocs (mkMini opSub.isConst) opSub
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
    modify fun s => {
      s with
      inProgress := s.inProgress.erase canonName
      instStack := s.instStack.tail
      instClassCache := s.instClassCache.insert canonName res
      emittedClassDecls := s.emittedClassDecls.insert canonName finalCd
      constEnv := s.constEnv.registerClassLayout canonName finalCd
      pendingClasses := fwdDecl? ++ s.pendingClasses ++ [(td.defNs, .classDecl finalCd)] ++ oolDecls
    }
    pure res

  /-- Check whether `sp.fd.params` matches `ftd.fd.params` after substituting `spCanon`. -/
  private partial def fnSpecParamsMatch (ftd : FnTemplateDef) (spCanon : List CanonTemplateArg)
      (sp : FnSpecDef) : MonoM Bool := do
    let env := buildSubstEnvFromArgs ftd.params spCanon
    match substFnDecl env ftd.fd with
    | .error _ => pure false
    | .ok fdSub =>
      if fdSub.params.length != sp.fd.params.length then return false
      let st ← get
      for (pa, pb) in fdSub.params.zip sp.fd.params do
        let rA : Except String QualType ← try
          pure (.ok (← normalizeQualType ftd.defNs ftd.defUsings pa.ty true))
        catch e => pure (.error e)
        let rB : Except String QualType ← try
          pure (.ok (← normalizeQualType sp.defNs sp.defUsings pb.ty true))
        catch e => pure (.error e)
        match rA, rB with
        | .ok ta, .ok tb =>
          if !constQualEq st.constEnv (stripTopValueConst ta) (stripTopValueConst tb) then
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
    let st0 ← get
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
    let originPath := if ftd.ovIdx == 0 then ftd.canonPath else s!"{ftd.canonPath}#ov{ftd.ovIdx}"
    let reg' ← MonadExcept.ofExcept
      (st0.mangleReg.checkAndRecord canonName originPath canonArgs false)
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
        let env := buildSubstEnvFromArgs ftd.params canonArgs
        pure (ftd.defNs, ftd.defUsings, ← MonadExcept.ofExcept (substFnDecl env ftd.fd))
    let retTy' ← normalizeQualType useNs useUsings fdSub.retTy false
    let params' ← fdSub.params.mapM fun p => do
      let pty' ← normalizeQualType useNs useUsings p.ty false
      let def'? ← p.defaultVal.mapM (monoExpr useNs useUsings {})
      pure { p with ty := pty', defaultVal := def'? }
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
      let (ssP, _) ← pruneIfConstexprStmtList useNs useUsings {} ss
      let (ssM, _) ← monoStmtList useNs useUsings initMini ssP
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
          ce := { ce with fns := ce.fns.insert canonName ent |>.insert localName ent }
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
    let st0 ← get
    let seenSet := st0.instMemberMethods.getD ent.clsCanon {}
    if seenSet.contains methInstName then
      return (methInstName, ent.md.isStatic)
    if st0.instStack.length >= maxInstDepth then
      throw (s!"template instantiation depth limit ({maxInstDepth}) exceeded " ++
        s!"in member '{ent.md.name}'")
    if st0.totalInsts >= maxTotalInsts then
      throw s!"template instantiation count limit ({maxTotalInsts}) exceeded"
    modify fun s => {
      s with
      instMemberMethods := s.instMemberMethods.insert ent.clsCanon (seenSet.insert methInstName)
      instStack := ppInstantiation s!"{ent.clsCanon}::{ent.md.name}" canonArgs :: s.instStack
      totalInsts := s.totalInsts + 1
    }
    let env := buildSubstEnvFromArgs ent.tparams canonArgs
    let mdSub ← MonadExcept.ofExcept (substMethodDecl env ent.md)
    let mdNamed := { mdSub with name := methInstName, isInline := true }
    let cd? := lookupClassDeclAny? st0 ent.clsCanon
    let isUnion := cd?.map (·.isUnion) |>.getD false
    let flds := cd?.map (·.fields) |>.getD []
    let mkMini (ps : List ParamDecl) : MiniTypeEnv :=
      mkClassMiniEnv ent.clsDefNs ent.clsLocalName isUnion ent.clsCanon flds mdNamed.isConst ps
    let mdFinal ← monoMethodDecl ent.clsDefNs ent.clsDefUsings ent.clsConstLocs mkMini mdNamed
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
    let mut env : SubstEnv := {
      typeMap := binds.typeBinds, valMap := binds.valBinds
      typePackMap := binds.typePackBinds, valPackMap := binds.valPackBinds
    }
    let mut out : List CanonTemplateArg := []
    for tp in tparams do
      match tp with
      | .typeParam nm defTy? =>
        if let some ty := binds.typeBinds.get? nm then
          out := out ++ [.typeArg ty]
        else if let some defRaw := defTy? then
          let defSub ← MonadExcept.ofExcept (substQualType env defRaw)
          let defNorm ← normalizeQualType tmplNs tmplUsings defSub true
          out := out ++ [.typeArg defNorm]
          env := { env with typeMap := env.typeMap.insert nm defNorm }
        else
          throw s!"could not deduce template type parameter '{nm}' for '{label}'"
      | .nonTypeParam ptyRaw nm defVal? =>
        if let some (vty, v) := binds.valBinds.get? nm then
          out := out ++ [.valArg vty v]
        else if let some defRaw := defVal? then
          let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
          let pty ← normalizeQualType tmplNs tmplUsings ptySub true
          let defSub ← MonadExcept.ofExcept (substExpr env defRaw)
          let rawV ← evalMonoConstInt tmplNs tmplUsings {} defSub
          let st ← get
          let normV := normalizeConstForTy st.constEnv pty rawV
          out := out ++ [.valArg pty normV]
          env := { env with valMap := env.valMap.insert nm (pty, normV) }
        else
          throw s!"could not deduce non-type template parameter '{nm}' for '{label}'"
      | .typePackParam nm =>
        let ts := binds.typePackBinds.getD nm []
        out := out ++ ts.map .typeArg
        env := { env with typePackMap := env.typePackMap.insert nm ts }
      | .nonTypePackParam ptyRaw nm =>
        let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
        let pty ← normalizeQualType tmplNs tmplUsings ptySub true
        let (_, vs) := binds.valPackBinds.getD nm (pty, [])
        out := out ++ vs.map (.valArg pty)
        env := { env with valPackMap := env.valPackMap.insert nm (pty, vs) }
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

  /-- Deduce and select the unique best function template candidate from `cands`. -/
  private partial def selectAndInstantiateFnTemplate (curNs : List String) (usings : ScopeUsings)
      (cands : List FnTemplateDef) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType))
      (argIsLVals : List Bool := []) : MonoM (List String × String) := do
    let st ← get
    let resolveTmpl (defNs : List String) (defU : ScopeUsings) (p : List String) (isG : Bool) :
        Option String :=
      lookupInNsTable st.nsClassTmpls defNs defU p isG
    let mut viable : List (FnTemplateDef × List CanonTemplateArg × Nat) := []
    let mut lastErr : String := "no viable function template candidate"
    for ftd in cands do
      if !hasAnyPackParam ftd.params && rawExplicitArgs.length > ftd.params.length then
        lastErr := s!"too many template arguments for '{ftd.canonPath}'"
        continue
      let prefRes : Except String (List CanonTemplateArg) ← try
        let pref ← normalizeExplicitPrefix ftd.canonPath ftd.defNs ftd.defUsings
          curNs usings ftd.params rawExplicitArgs
        pure (.ok pref)
      catch err => pure (.error err)
      match prefRes with
      | .error err => lastErr := err; continue
      | .ok explicitCanon =>
        let stNow ← get
        let expAlias := expandAliasAppInDeduce stNow ftd.defNs ftd.defUsings
        let dctx := mkDeduceCtx ftd.params stNow.mangleReg.instOrigin
          (resolveTmpl ftd.defNs ftd.defUsings) stNow.constEnv (expandAliasApp := expAlias)
        match deduceFnTemplateBindings dctx ftd.params explicitCanon ftd.fd.params
            argTys argIsLVals with
        | .error err => lastErr := err; continue
        | .ok binds =>
          let finRes : Except String (List CanonTemplateArg) ← try
            let fin ← finalizeDeducedArgs ftd.canonPath ftd.defNs ftd.defUsings ftd.params binds
            pure (.ok fin)
          catch err => pure (.error err)
          match finRes with
          | .error err => lastErr := err; continue
          | .ok fullArgs =>
            let env := buildSubstEnvFromArgs ftd.params fullArgs
            let instPs := (substParamList env ftd.fd.params).toOption.map (·.1) |>.getD []
            let rk := rankInstantiatedFnParams instPs argTys argIsLVals |>.getD 0
            viable := viable ++ [(ftd, fullArgs, rk)]
    match viable with
    | [] => throw lastErr
    | [(winner, args, _)] => instantiateFnTemplate winner args
    | _ =>
      let bestRank := viable.foldl (fun acc (_, _, r) => Nat.min acc r) 99
      let bestCands := viable.filter (·.2.2 == bestRank)
      match bestCands with
      | [(winner, args, _)] => instantiateFnTemplate winner args
      | _ =>
        let stNow ← get
        let winners := bestCands.filter fun (fA, _, _) =>
          bestCands.all fun (fB, _, _) =>
            (fA.fd == fB.fd && fA.params == fB.params) ||
            isMoreSpecializedFn stNow.mangleReg.instOrigin
              (resolveTmpl fA.defNs fA.defUsings) stNow.constEnv
              fA.params fA.fd.params fB.params fB.fd.params
              (expandAliasAppInDeduce stNow fA.defNs fA.defUsings)
        match winners with
        | [(w, args, _)] => instantiateFnTemplate w args
        | _ =>
          let nm := (cands.head?.map (·.canonPath)).getD "<template>"
          throw s!"ambiguous call to overloaded function template '{nm}'"

  private partial def monoMethodDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (mkMini : List ParamDecl → MiniTypeEnv)
      (md : MethodDecl) : MonoM MethodDecl := do
    let retTy' ← normalizeQualType curNs usings md.retTy false
    let params' ← md.params.mapM fun p => do
      let pty' ← normalizeQualType curNs usings p.ty false
      let def'? ← p.defaultVal.mapM (monoExpr curNs usings {})
      pure { p with ty := pty', defaultVal := def'? }
    let body'? ← md.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings (mkMini params') ssP
      pure ssM
    pure { md with retTy := retTy', params := params', body := body'? }

  private partial def monoCtorDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (mkMini : List ParamDecl → MiniTypeEnv)
      (c : CtorDecl) : MonoM CtorDecl := do
    let params' ← c.params.mapM fun p => do
      let pty' ← normalizeQualType curNs usings p.ty false
      let def'? ← p.defaultVal.mapM (monoExpr curNs usings {})
      pure { p with ty := pty', defaultVal := def'? }
    let mEnv := mkMini params'
    let inits' ← c.inits.mapM fun mi => do
      pure { mi with args := ← mi.args.mapM (monoExpr curNs usings mEnv) }
    let body'? ← c.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings mEnv ssP
      pure ssM
    pure { c with params := params', inits := inits', body := body'? }

  private partial def monoDtorDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (mEnv : MiniTypeEnv) (dt : DtorDecl) :
      MonoM DtorDecl := do
    let body'? ← dt.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings mEnv ssP
      pure ssM
    pure { dt with body := body'? }

  private partial def monoAssignOpDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (mkMini : List ParamDecl → MiniTypeEnv)
      (a : AssignOpDecl) : MonoM AssignOpDecl := do
    let retTy' ← normalizeQualType curNs usings a.retTy false
    let pty' ← normalizeQualType curNs usings a.param.ty false
    let p' := { a.param with ty := pty' }
    let body'? ← a.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings (mkMini [p']) ssP
      pure ssM
    pure { a with retTy := retTy', param := p', body := body'? }

  private partial def monoOperatorDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (mkMini : List ParamDecl → MiniTypeEnv)
      (od : OperatorDecl) : MonoM OperatorDecl := do
    let retTy' ← normalizeQualType curNs usings od.retTy false
    let params' ← od.params.mapM fun p => do
      pure { p with ty := ← normalizeQualType curNs usings p.ty false }
    let body'? ← od.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings (mkMini params') ssP
      pure ssM
    pure { od with retTy := retTy', params := params', body := body'? }

  private partial def monoNestedDecl (outerNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String (QualType × Int)) (d : CppDecl) :
      MonoM (CppDecl × ScopeUsings) := do
    match d with
    | .classDecl cd =>
      if cd.isForwardDecl then
        let subCanon := manglePath (outerNs ++ [cd.name])
        let tag := if cd.isUnion then CppType.unionTag [subCanon] false
          else CppType.structTag [subCanon] false
        let u' := {
          usings with typeAliases := usings.typeAliases.insert cd.name (QualType.plain tag)
        }
        return (.classDecl cd, u')
      let subCanon := manglePath (outerNs ++ [cd.name])
      let (baseCls', baseTArgs') ← match cd.baseClass, cd.baseTemplateArgs with
        | some (bIsG, bPath), some bTArgs =>
          let (bp, bg) ← resolveTemplateClassApp outerNs usings bPath bIsG bTArgs
          pure (some (bg, bp), none)
        | bc, _ => pure (bc, none)
      let bases' := match cd.bases, baseCls' with
        | b0 :: rest, some (bg, bp) => { b0 with isGlobal := bg, basePath := bp } :: rest
        | bs, _ => bs
      let mut subUsings := usings
      let mut aliases' : List (String × QualType) := []
      for (anm, aty) in cd.typeAliases do
        let nty ← normalizeQualType outerNs subUsings aty false
        aliases' := aliases' ++ [(anm, nty)]
        subUsings := { subUsings with typeAliases := subUsings.typeAliases.insert anm nty }
      let mut subConstsLocs := constLocs
      let mut consts' : List ConstexprDecl := []
      for c in cd.consts do
        let cty ← normalizeQualType outerNs subUsings c.ty false
        let cInit ← prepareConstExpr outerNs subUsings subConstsLocs c.init
        let v ← evalMonoConstInt outerNs subUsings subConstsLocs cInit
        let stC ← get
        let nv := normalizeConstForTy stC.constEnv cty v
        subConstsLocs := subConstsLocs.insert c.name (cty, nv)
        let litE := mkTypedConstExpr stC.constEnv cty nv
        consts' := consts' ++ [{ c with ty := cty, init := litE }]
        modify fun s => {
          s with
          constEnv := {
            s.constEnv with
            consts := s.constEnv.consts.insert s!"{subCanon}::{c.name}" nv
              |>.insert s!"{subCanon}__{c.name}" nv |>.insert s!"{cd.name}::{c.name}" nv
            constTys := s.constEnv.constTys.insert s!"{subCanon}::{c.name}" cty
              |>.insert s!"{cd.name}::{c.name}" cty
          }
        }
      let subOuterNs := outerNs ++ [cd.name]
      let mut nested' : List CppDecl := []
      for nd in cd.nestedDecls do
        let (nd', subU') ← monoNestedDecl subOuterNs subUsings subConstsLocs nd
        nested' := nested' ++ [nd']
        subUsings := subU'
      for (saCond, saMsg) in cd.staticAsserts do
        let vc ← evalMonoConstInt outerNs subUsings subConstsLocs saCond
        if vc == 0 then throw s!"static assertion failed in '{subCanon}': \"{saMsg}\""
      let tag := if cd.isUnion then CppType.unionTag [subCanon] false
        else CppType.structTag [subCanon] false
      let subUsingsSelf :=
        { subUsings with typeAliases := subUsings.typeAliases.insert cd.name (QualType.plain tag) }
      let flds' ← cd.fields.mapM fun f => do
        let fty ← normalizeQualType outerNs subUsingsSelf f.ty false
        let bw'? ← match f.bitWidth, f.bitWidthExpr with
          | some w, _ => pure (some w)
          | none, some we =>
            let v ← evalMonoConstInt outerNs subUsingsSelf subConstsLocs we
            if v < 0 then throw s!"negative bitfield width ({v})"
            pure (some v.toNat)
          | none, none => pure none
        pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }
      let prelimSub : ClassDecl := {
        cd with
        bases := bases', baseClass := baseCls', baseTemplateArgs := baseTArgs'
        fields := flds', typeAliases := aliases', consts := consts', nestedDecls := nested'
        staticAsserts := [], templateMethods := []
      }
      modify fun s => {
        s with
        nsClasses := insertNsMap s.nsClasses (manglePath outerNs) cd.name subCanon
        concreteClasses := s.concreteClasses.insert subCanon prelimSub
        emittedClassDecls := s.emittedClassDecls.insert subCanon prelimSub
        concreteClassNs := s.concreteClassNs.insert subCanon outerNs
        constEnv := s.constEnv.registerClassLayout subCanon prelimSub
      }
      if !cd.templateMethods.isEmpty then
        let ents := buildMemberTmplEntries subCanon outerNs subUsingsSelf cd.name subConstsLocs
          cd.templateMethods
        modify fun s => { s with classTmplMethods := s.classTmplMethods.insert subCanon ents }
      let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
        mkClassMiniEnv outerNs cd.name cd.isUnion subCanon flds' isC ps
      let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
        pure (nm, ← monoExpr outerNs subUsingsSelf (mkMini false []) e)
      let methods' ← cd.methods.mapM fun m =>
        monoMethodDecl outerNs subUsingsSelf subConstsLocs (mkMini m.isConst) m
      let ctors' ← cd.ctors.mapM fun c =>
        monoCtorDecl outerNs subUsingsSelf subConstsLocs (mkMini false) c
      let dtor'? ← cd.dtor.mapM fun dt =>
        monoDtorDecl outerNs subUsingsSelf subConstsLocs (mkMini false []) dt
      let assigns' ← cd.assignOps.mapM fun a =>
        monoAssignOpDecl outerNs subUsingsSelf subConstsLocs (mkMini false) a
      let ops' ← cd.operators.mapM fun o =>
        monoOperatorDecl outerNs subUsingsSelf subConstsLocs (mkMini o.isConst) o
      let stEnd ← get
      let extraMs := stEnd.extraClassMethods.getD subCanon []
      let cd' : ClassDecl := {
        prelimSub with
        fieldDefaults := fDefs', methods := methods' ++ extraMs
        ctors := ctors', dtor := dtor'?, assignOps := assigns', operators := ops'
      }
      modify fun s => {
        s with
        concreteClasses := s.concreteClasses.insert subCanon cd'
        emittedClassDecls := s.emittedClassDecls.insert subCanon cd'
        constEnv := s.constEnv.registerClassLayout subCanon cd'
      }
      let outerU' := {
        usings with typeAliases := usings.typeAliases.insert cd.name (QualType.plain tag)
      }
      pure (.classDecl cd', outerU')
    | .enumDecl ed =>
      let baseTy ← match ed.baseTy with
        | some bt => normalizeQualType outerNs usings bt false
        | none => pure (QualType.plain CppType.i32)
      let mut nextV : Int := 0
      let mut items' : List EnumItem := []
      let st0 ← get
      let mut consts := st0.constEnv.consts
      let mut constTys := st0.constEnv.constTys
      let enmCanon? := ed.name.map fun enm => manglePath (outerNs ++ [enm])
      let itemTy : QualType := match enmCanon? with
        | some ec => if ed.isScoped then QualType.mkConst (.enumTag [ec] false)
                     else { baseTy with isConst := true }
        | none => { baseTy with isConst := true }
      for it in ed.items do
        let v ← match it.val with
          | some ve => evalMonoConstInt outerNs usings constLocs ve
          | none => pure nextV
        let stC ← get
        let nv := normalizeConstForTy stC.constEnv baseTy v
        nextV := nv + 1
        if !ed.isScoped then
          consts := consts.insert it.name nv
          constTys := constTys.insert it.name itemTy
        if let some enm := ed.name then
          let qk := String.intercalate "::" (outerNs ++ [enm, it.name])
          let mk := manglePath (outerNs ++ [enm, it.name])
          consts := consts.insert s!"{enm}::{it.name}" nv |>.insert qk nv |>.insert mk nv
          constTys := constTys.insert s!"{enm}::{it.name}" itemTy |>.insert qk itemTy
            |>.insert mk itemTy
        items' := items' ++ [{ it with val := some (mkTypedConstExpr stC.constEnv baseTy nv) }]
      let mut outerU' := usings
      modify fun s =>
        let ce1 := { s.constEnv with consts, constTys }
        match ed.name, enmCanon? with
        | some enm, some ec =>
          {
            s with
            nsEnums := insertNsMap s.nsEnums (manglePath outerNs) enm ec
            constEnv := {
              ce1 with enumBases := ce1.enumBases.insert ec baseTy |>.insert enm baseTy
            }
          }
        | _, _ => { s with constEnv := ce1 }
      if let (some enm, some ec) := (ed.name, enmCanon?) then
        outerU' := {
          usings with
          typeAliases := usings.typeAliases.insert enm (QualType.plain (.enumTag [ec] false))
        }
      pure (.enumDecl { ed with baseTy := some baseTy, items := items' }, outerU')
    | .typedefDecl anm aty =>
      let nty ← normalizeQualType outerNs usings aty false
      let u' := { usings with typeAliases := usings.typeAliases.insert anm nty }
      pure (.typedefDecl anm nty, u')
    | other => pure (other, usings)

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
      let mut innerLocs := mEnv.locals
      for c in caps' do
        match c with
        | .initVal nm ie =>
          if let some it := inferMiniExprTy stNow curNs usings mEnv ie then
            innerLocs := innerLocs.insert nm it.stripRef
        | .initRef nm ie =>
          if let some it := inferMiniExprTy stNow curNs usings mEnv ie then
            innerLocs := innerLocs.insert nm (QualType.plain (.ref it.stripRef))
        | _ => pure ()
      for p in ps' do
        if let some pnm := p.name then
          innerLocs := innerLocs.insert pnm p.ty
      let (body', _) ← monoStmtList curNs usings { mEnv with locals := innerLocs } body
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
            let preArgTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
            let hasConcrete := hasMatchingConcreteMethod st1 curNs usings clsCanon meth
              (some rt.stripRef.isConst) preArgTys
            if !hasConcrete then
              let args'' ← desugarLambdaArgs curNs usings mEnv args'
              let st2 ← get
              let argTys := args''.map (inferMiniExprTy st2 curNs usings mEnv)
              let argLVals := args''.map (exprIsLValMini st2 curNs usings mEnv)
              let (mInst, _) ←
                selectAndInstantiateMemberTemplate curNs usings ents [] argTys argLVals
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
              let preArgTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
              let hasConcrete := hasMatchingConcreteMethod st1 curNs usings clsCanon meth
                (some inner.isConst) preArgTys
              if !hasConcrete then
                let args'' ← desugarLambdaArgs curNs usings mEnv args'
                let st2 ← get
                let argTys := args''.map (inferMiniExprTy st2 curNs usings mEnv)
                let argLVals := args''.map (exprIsLValMini st2 curNs usings mEnv)
                let (mInst, _) ←
                  selectAndInstantiateMemberTemplate curNs usings ents [] argTys argLVals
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
          (if st.lazyClassMethods.contains (manglePath clsPath) then some (manglePath clsPath)
           else resolveClassNameCanon? st curNs usings (QualType.plain (.named clsPath isG))
             mEnv.enclosingClass?)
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
            let preArgTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
            let thisConst := (mEnv.locals.get? "this").map fun t =>
              match t.ty with | .ptr inn => inn.isConst | _ => false
            let hasConcrete := hasMatchingConcreteMethod st1 curNs usings clsCanon methNm
              thisConst preArgTys
            if !hasConcrete then
              let args'' ← desugarLambdaArgs curNs usings mEnv args'
              let st2 ← get
              let argTys := args''.map (inferMiniExprTy st2 curNs usings mEnv)
              let argLVals := args''.map (exprIsLValMini st2 curNs usings mEnv)
              let (mInst, isSt) ←
                selectAndInstantiateMemberTemplate curNs usings ents [] argTys argLVals
              if isSt then return .call [mInst] false args''
              else return .arrowMethodCall .thisExpr mInst args''
      -- Check deduced free function template call (preferring non-template exact arity if present)
      let st2 ← get
      if let some fnCanon := lookupInNsTable st2.nsFnTmpls curNs usings fnPath isG then
        let hasExactConcrete := match lookupInNsTable st2.nsFns curNs usings fnPath isG with
          | some cCanon =>
            (st2.concreteFns.getD cCanon []).any fun fd =>
              args'.length <= fd.params.length &&
              (fd.params.drop args'.length).all (·.defaultVal.isSome)
          | none => false
        if !hasExactConcrete then
          let args'' ← desugarLambdaArgs curNs usings mEnv args'
          let st3 ← get
          let cands := st3.fnTmpls.getD fnCanon []
          let argTys := args''.map (inferMiniExprTy st3 curNs usings mEnv)
          let argLVals := args''.map (exprIsLValMini st3 curNs usings mEnv)
          let (fNs, fLocal) ←
            selectAndInstantiateFnTemplate curNs usings cands [] argTys argLVals
          let (fp, fg) := instFullPath fNs fLocal
          return .call fp fg args''
      pure (.call fnPath isG args')
    | other =>
      AstMap.mapExprTypesAndChildrenM
        (fun ty => normalizeQualType curNs usings ty false)
        (monoExpr curNs usings mEnv) other

  private partial def selectAndInstantiateMemberTemplate (curNs : List String)
      (usings : ScopeUsings) (ents : List MemberTmplEntry) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType))
      (argIsLVals : List Bool := []) : MonoM (String × Bool) := do
    let st ← get
    let resolveTmpl (defNs : List String) (defU : ScopeUsings) (p : List String) (isG : Bool) :
        Option String :=
      lookupInNsTable st.nsClassTmpls defNs defU p isG
    let mut viable : List (MemberTmplEntry × List CanonTemplateArg × Nat) := []
    let mut lastErr : String := "no viable member function template candidate"
    for ent in ents do
      if !hasAnyPackParam ent.tparams && rawExplicitArgs.length > ent.tparams.length then
        lastErr := s!"too many template arguments for member '{ent.md.name}'"
        continue
      let prefRes : Except String (List CanonTemplateArg) ← try
        let pref ← normalizeExplicitPrefix ent.md.name ent.clsDefNs ent.clsDefUsings
          curNs usings ent.tparams rawExplicitArgs
        pure (.ok pref)
      catch err => pure (.error err)
      match prefRes with
      | .error err => lastErr := err; continue
      | .ok explicitCanon =>
        let stNow ← get
        let expAlias := expandAliasAppInDeduce stNow ent.clsDefNs ent.clsDefUsings
        let dctx := mkDeduceCtx ent.tparams stNow.mangleReg.instOrigin
          (resolveTmpl ent.clsDefNs ent.clsDefUsings) stNow.constEnv (expandAliasApp := expAlias)
        match deduceFnTemplateBindings dctx ent.tparams explicitCanon ent.md.params
            argTys argIsLVals with
        | .error err => lastErr := err; continue
        | .ok binds =>
          let finRes : Except String (List CanonTemplateArg) ← try
            pure (.ok (← finalizeDeducedArgs ent.md.name ent.clsDefNs ent.clsDefUsings
              ent.tparams binds))
          catch err => pure (.error err)
          match finRes with
          | .error err => lastErr := err; continue
          | .ok fullArgs =>
            let env := buildSubstEnvFromArgs ent.tparams fullArgs
            let instPs := (substParamList env ent.md.params).toOption.map (·.1) |>.getD []
            let rk := rankInstantiatedFnParams instPs argTys argIsLVals |>.getD 0
            viable := viable ++ [(ent, fullArgs, rk)]
    match viable with
    | [] => throw lastErr
    | [(w, args, _)] => instantiateMemberTemplate w args
    | _ =>
      let bestRank := viable.foldl (fun acc (_, _, r) => Nat.min acc r) 99
      let bestCands := viable.filter (·.2.2 == bestRank)
      match bestCands with
      | [(w, args, _)] => instantiateMemberTemplate w args
      | _ =>
        let stNow ← get
        let winners := bestCands.filter fun (eA, _, _) =>
          bestCands.all fun (eB, _, _) =>
            (eA.md == eB.md && eA.tparams == eB.tparams) ||
            isMoreSpecializedFn stNow.mangleReg.instOrigin
              (resolveTmpl eA.clsDefNs eA.clsDefUsings) stNow.constEnv
              eA.tparams eA.md.params eB.tparams eB.md.params
              (expandAliasAppInDeduce stNow eA.clsDefNs eA.clsDefUsings)
        match winners with
        | [(w, args, _)] => instantiateMemberTemplate w args
        | _ => throw s!"ambiguous call to member function template '{(ents.head!.md.name)}'"

  private partial def monoLVal (curNs : List String) (usings : ScopeUsings) (mEnv : MiniTypeEnv)
      (lv : CppLVal) : MonoM CppLVal :=
    AstMap.mapLValExprsM (monoExpr curNs usings mEnv) lv

  private partial def monoStmtList (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (stmts : List CppStmt) : MonoM (List CppStmt × MiniTypeEnv) := do
    let mut cur := mEnv
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next) ← monoStmt curNs usings cur s
      cur := next
      out := out ++ [s']
    pure (out, cur)

  private partial def monoStmt (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (s : CppStmt) : MonoM (CppStmt × MiniTypeEnv) := do
    match s with
    | .block ss =>
      let (ss', _) ← monoStmtList curNs usings mEnv ss
      pure (.block ss', mEnv)
    | .decl ty nm init =>
      let ty' ← normalizeQualType curNs usings ty false
      let init' ← AstMap.mapInitValExprsM (monoExpr curNs usings mEnv) init
      let mem' := if ty'.isRef || (ty'.ty matches .array _ _) then mEnv.memBacked.insert nm
        else mEnv.memBacked.erase nm
      pure (.decl ty' nm init',
        { mEnv with locals := mEnv.locals.insert nm ty', memBacked := mem' })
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
        | none => mEnv
      pure (.autoDecl ty' nm init', mEnv')
    | .ctorDecl ty nm args =>
      let ty' ← normalizeQualType curNs usings ty false
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let mem' := if ty'.isRef || (ty'.ty matches .array _ _) then mEnv.memBacked.insert nm
        else mEnv.memBacked.erase nm
      pure (.ctorDecl ty' nm args',
        { mEnv with locals := mEnv.locals.insert nm ty', memBacked := mem' })
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let mut cur := mEnv
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .decl ty nm =>
          let ty' ← normalizeQualType curNs usings ty false
          tgts' := tgts' ++ [.decl ty' nm]
          cur := { cur with locals := cur.locals.insert nm ty' }
        | .lval lv => tgts' := tgts' ++ [.lval (← monoLVal curNs usings cur lv)]
        | .discard => tgts' := tgts' ++ [.discard]
      pure (.callStmt tgts' fn isG args', cur)
    | .forStmt i? c? st? b =>
      let (i'?, forEnv) ← match i? with
        | some (.block ss) =>
          let (ss', e1) ← monoStmtList curNs usings mEnv ss
          pure (some (.block ss'), e1)
        | some initS =>
          let (ip, e1) ← monoStmt curNs usings mEnv initS
          pure (some ip, e1)
        | none => pure (none, mEnv)
      let c'? ← c?.mapM (monoExpr curNs usings forEnv)
      let st'? ← match st? with
        | some stS => let (sp, _) ← monoStmt curNs usings forEnv stS; pure (some sp)
        | none => pure none
      let (b', _) ← monoStmt curNs usings forEnv b
      pure (.forStmt i'? c'? st'? b', mEnv)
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
      let (b', _) ← monoStmt curNs usings
        {
          mEnv with
          locals := mEnv.locals.insert v varTy
          memBacked := if varTy.isRef then mEnv.memBacked.insert v else mEnv.memBacked.erase v
        } b
      pure (.rangeFor ty' v r' b', mEnv)
    | .switchStmt sc arms =>
      let sc' ← monoExpr curNs usings mEnv sc
      let arms' ← arms.mapM fun a => do
        let vs' ← a.vals.mapM (monoExpr curNs usings mEnv)
        let (bd', _) ← monoStmtList curNs usings mEnv a.body
        pure { a with vals := vs', body := bd' }
      pure (.switchStmt sc' arms', mEnv)
    | .labelStmt lbl inner =>
      let (inner', next) ← monoStmt curNs usings mEnv inner
      pure (.labelStmt lbl inner', next)
    | .tryStmt ty nm e =>
      let ty' ← normalizeQualType curNs usings ty false
      let e' ← monoExpr curNs usings mEnv e
      pure (.tryStmt ty' nm e', { mEnv with locals := mEnv.locals.insert nm ty' })
    | .usingStmt (.typeAlias alias tgt) =>
      let tgt' ← normalizeQualType curNs usings tgt false
      pure (.usingStmt (.typeAlias alias tgt'), mEnv)
    | other =>
      let s' ← AstMap.mapStmtChildrenM (monoExpr curNs usings mEnv) (monoLVal curNs usings mEnv)
        (fun st => do pure (← monoStmt curNs usings mEnv st).1) other
      pure (s', mEnv)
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
      let init' ← prepareConstExpr curNs usings {} cd.init
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++
        [wrapInScope curNs inExternC (.constexprDecl { cd with ty := ty', init := init' })]
    | .staticAssert c msg =>
      let c' ← prepareConstExpr curNs usings {} c
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.staticAssert c' msg)]
    | .constTable td =>
      let elemTy' ← normalizeQualType curNs usings td.elemTy false
      let lenE'? ← td.lenExpr.mapM (prepareConstExpr curNs usings {})
      let init' ← td.init.mapM (prepareConstExpr curNs usings {})
      let canon := manglePath (curNs ++ [td.name])
      let qual := String.intercalate "::" (curNs ++ [td.name])
      let stC ← get
      let tblLen := match lenE'? with
        | some le =>
          match evalConstInt stC.constEnv {} 1024 le with
          | .ok v => if v >= 0 then v.toNat else init'.length
          | .error _ => init'.length
        | none =>
          match td.strInit with
          | some s => s.length + 1
          | none => init'.length
      let tblTy := QualType.mkConst (.array { elemTy' with isConst := true } (some tblLen))
      modify fun s => {
        s with
        nsConstVars := insertNsMap s.nsConstVars (manglePath curNs) td.name tblTy
        constEnv := {
          s.constEnv with
          constTys := s.constEnv.constTys.insert td.name tblTy |>.insert canon tblTy
            |>.insert qual tblTy
        }
      }
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.constTable {
        td with elemTy := elemTy', lenExpr := lenE'?, init := init'
      })]
    | .classDecl cd =>
      if cd.isForwardDecl then
        out := out ++ [wrapInScope curNs inExternC d]
      else
        let canon := manglePath (curNs ++ [cd.name])
        let (baseCls', baseTArgs') ← match cd.baseClass, cd.baseTemplateArgs with
          | some (bIsG, bPath), some bTArgs =>
            let (bp, bg) ← resolveTemplateClassApp curNs usings bPath bIsG bTArgs
            pure (some (bg, bp), none)
          | bc, _ => pure (bc, none)
        let bases' := match cd.bases, baseCls' with
          | b0 :: rest, some (bg, bp) => { b0 with isGlobal := bg, basePath := bp } :: rest
          | bs, _ => bs
        let mut clsUsings := usings
        let mut aliases' : List (String × QualType) := []
        for (a, t) in cd.typeAliases do
          let nt ← normalizeQualType curNs clsUsings t false
          aliases' := aliases' ++ [(a, nt)]
          clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert a nt }
        let mut clsConstLocs : Std.HashMap String (QualType × Int) := {}
        let mut consts' : List ConstexprDecl := []
        for c in cd.consts do
          let cty ← normalizeQualType curNs clsUsings c.ty false
          let cInit ← prepareConstExpr curNs clsUsings clsConstLocs c.init
          let evalRes : Except String Int ←
            try
              let val ← evalMonoConstInt curNs clsUsings clsConstLocs cInit
              pure (Except.ok val)
            catch e => pure (Except.error e)
          if let Except.ok v := evalRes then
            let stC ← get
            let nv := normalizeConstForTy stC.constEnv cty v
            clsConstLocs := clsConstLocs.insert c.name (cty, nv)
            consts' := consts' ++
              [{ c with ty := cty, init := mkTypedConstExpr stC.constEnv cty nv }]
          else
            consts' := consts' ++ [{ c with ty := cty, init := cInit }]
        let outerNs := curNs ++ [cd.name]
        let mut nested' : List CppDecl := []
        for nd in cd.nestedDecls do
          let (nd', clsU') ← monoNestedDecl outerNs clsUsings clsConstLocs nd
          nested' := nested' ++ [nd']
          clsUsings := clsU'
        let flds' ← cd.fields.mapM fun f => do
          let fty ← normalizeQualType curNs clsUsings f.ty false
          let bw'? ← match f.bitWidth, f.bitWidthExpr with
            | some w, _ => pure (some w)
            | none, some we =>
              let v ← evalMonoConstInt curNs clsUsings clsConstLocs we
              if v < 0 then throw s!"negative bitfield width ({v}) in '{cd.name}'"
              pure (some v.toNat)
            | none, none => pure none
          pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }
        let sas' ← cd.staticAsserts.mapM fun (c, msg) => do
          pure (← prepareConstExpr curNs clsUsings clsConstLocs c, msg)
        let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
          mkClassMiniEnv curNs cd.name cd.isUnion canon flds' isC ps
        let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
          pure (nm, ← monoExpr curNs clsUsings (mkMini false []) e)
        let methods' ← cd.methods.mapM fun m =>
          monoMethodDecl curNs clsUsings clsConstLocs (mkMini m.isConst) m
        let ctors' ← cd.ctors.mapM fun c =>
          monoCtorDecl curNs clsUsings clsConstLocs (mkMini false) c
        let dtor'? ← cd.dtor.mapM fun dt =>
          monoDtorDecl curNs clsUsings clsConstLocs (mkMini false []) dt
        let assigns' ← cd.assignOps.mapM fun a =>
          monoAssignOpDecl curNs clsUsings clsConstLocs (mkMini false) a
        let ops' ← cd.operators.mapM fun o =>
          monoOperatorDecl curNs clsUsings clsConstLocs (mkMini o.isConst) o
        let stAfter ← get
        let extraMs := stAfter.extraClassMethods.getD canon []
        let cd' : ClassDecl := {
          cd with
          bases := bases', baseClass := baseCls', baseTemplateArgs := baseTArgs'
          fields := flds', fieldDefaults := fDefs', typeAliases := aliases', consts := consts'
          staticAsserts := sas', nestedDecls := nested', templateMethods := []
          methods := methods' ++ extraMs, ctors := ctors', dtor := dtor'?
          assignOps := assigns', operators := ops'
        }
        modify fun s => {
          s with
          concreteClasses := s.concreteClasses.insert canon cd'
          constEnv := s.constEnv.registerClassLayout canon cd'
        }
        let (pCls, pFns) ← drainPending
        out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.classDecl cd')]
    | .fnDecl fd =>
      let retTy' ← normalizeQualType curNs usings fd.retTy false
      let params' ← fd.params.mapM fun p => do
        let pty' ← normalizeQualType curNs usings p.ty false
        let def'? ← p.defaultVal.mapM (monoExpr curNs usings {})
        pure { p with ty := pty', defaultVal := def'? }
      let stNow ← get
      let (initMini, initConstLocs) := match fd.qualClass with
        | some qc =>
          (mkOutOfLineMiniEnv stNow curNs usings qc fd.isStatic fd.isConstMethod params',
           classConstLocsAt stNow curNs usings qc)
        | none =>
          ({
            locals := params'.foldl (fun m p =>
              match p.name with | some nm => m.insert nm p.ty | none => m) {}
            memBacked := mkMemBackedSet params'
          }, {})
      let body'? ← fd.body.mapM fun ss => do
        let (ssP, _) ← pruneIfConstexprStmtList curNs usings initConstLocs ss
        let (ssM, _) ← monoStmtList curNs usings initMini ssP
        pure ssM
      let (pCls, pFns) ← drainPending
      let fd' : FnDecl := { fd with retTy := retTy', params := params', body := body'? }
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.fnDecl fd')]
    | .operatorDecl od =>
      let stNow ← get
      let (mkMini, cLocs) := match od.qualClass with
        | some qc =>
          (mkOutOfLineMiniEnv stNow curNs usings qc od.isStatic od.isConst,
           classConstLocsAt stNow curNs usings qc)
        | none =>
          (fun ps => {
            locals := ps.foldl (fun m p =>
              match p.name with | some nm => m.insert nm p.ty | none => m) {}
            memBacked := mkMemBackedSet ps
          }, {})
      let od' ← monoOperatorDecl curNs usings cLocs mkMini od
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.operatorDecl od')]
    | .outOfLineCtor qc c =>
      let stNow ← get
      let cLocs := classConstLocsAt stNow curNs usings qc
      let c' ← monoCtorDecl curNs usings cLocs
        (mkOutOfLineMiniEnv stNow curNs usings qc false false) c
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineCtor qc c')]
    | .outOfLineDtor qc dt =>
      let stNow ← get
      let cLocs := classConstLocsAt stNow curNs usings qc
      let dt' ← monoDtorDecl curNs usings cLocs
        (mkOutOfLineMiniEnv stNow curNs usings qc false false []) dt
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineDtor qc dt')]
    | .outOfLineAssignOp qc a =>
      let stNow ← get
      let cLocs := classConstLocsAt stNow curNs usings qc
      let a' ← monoAssignOpDecl curNs usings cLocs
        (mkOutOfLineMiniEnv stNow curNs usings qc false false) a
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
    let allDecls := attachLateMemberMethods st.extraClassMethods [] (decls1 ++ remCls ++ remFns)
    pure { decls := allDecls }
  let (outUnit, _) ← run.run {}
  pure outUnit

end LeanQbe.T.Frontend.C0.Cpp
