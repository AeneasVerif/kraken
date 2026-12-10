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

private def hasAnyPackParam (params : List TemplateParam) : Bool :=
  params.any fun
    | .typePackParam _ | .nonTypePackParam _ _ => true
    | _ => false

private def stripTopValueConst (qt : QualType) : QualType :=
  if qt.isAnyRef then qt else { qt with isConst := false }

private def sameTmplParamKind : TemplateParam → TemplateParam → Bool
  | .typeParam _ _, .typeParam _ _ => true
  | .nonTypeParam t1 _ _, .nonTypeParam t2 _ _ => stripTopValueConst t1 == stripTopValueConst t2
  | .typePackParam _, .typePackParam _ => true
  | .nonTypePackParam t1 _, .nonTypePackParam t2 _ => stripTopValueConst t1 == stripTopValueConst t2
  | _, _ => false

private def sameRawFnTmplSig (ps1 ps2 : List TemplateParam) (fd1 fd2 : FnDecl) : Bool :=
  ps1.length == ps2.length &&
  (ps1.zip ps2).all (fun (a, b) => sameTmplParamKind a b) &&
  fd1.params.length == fd2.params.length &&
  (fd1.params.zip fd2.params).all fun (a, b) =>
    stripTopValueConst a.ty == stripTopValueConst b.ty

private def buildMemberTmplEntries (clsCanon : String) (defNs : List String)
    (defUsings : ScopeUsings) (localName : String)
    (tms : List (List TemplateParam × MethodDecl)) : List MemberTmplEntry := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  let mut out : List MemberTmplEntry := []
  for (mtps, md) in tms do
    let k := counts.getD md.name 0
    counts := counts.insert md.name (k + 1)
    out := out ++ [{
      clsCanon, clsDefNs := defNs, clsDefUsings := defUsings
      clsLocalName := localName, tparams := mtps, md, ovIdx := k
    }]
  return out

private def attachOutOfLineToClass (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (tparams : List TemplateParam) (clsArgs : List TemplateArg)
    (attachPrimary : ClassTemplateDef → ClassTemplateDef)
    (attachSpec : ClassSpecDef → ClassSpecDef) : MonoM Unit := do
  let st ← get
  let some tmplCanon := lookupInNsTable st.nsClassTmpls curNs usings qc false
    | throw s!"unknown class template '{String.intercalate "::" qc}' in out-of-line definition"
  let some td := st.classTmpls.get? tmplCanon
    | throw s!"internal error: missing class template '{tmplCanon}'"
  -- Check if out-of-line definition targets an explicit specialization (`template<>`)
  if tparams.isEmpty then
    let mut found := false
    let mut explicit' : List ClassSpecDef := []
    for es in td.explicitSpecs do
      if es.specArgs == clsArgs then
        found := true
        explicit' := explicit' ++ [attachSpec es]
      else
        explicit' := explicit' ++ [es]
    if found then
      let td' := { td with explicitSpecs := explicit' }
      modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon td' }
      return ()
  -- Check if out-of-line definition targets a partial specialization
  let mut matchedPartial := false
  let mut partial' : List ClassSpecDef := []
  for ps in td.partialSpecs do
    if ps.params.length == tparams.length && ps.specArgs == clsArgs then
      matchedPartial := true
      partial' := partial' ++ [attachSpec ps]
    else
      partial' := partial' ++ [ps]
  if matchedPartial then
    modify fun s =>
      { s with classTmpls := s.classTmpls.insert tmplCanon { td with partialSpecs := partial' } }
    return ()
  -- Otherwise attach to primary template (checking parameter arity)
  if !hasAnyPackParam td.params &&
      (tparams.length != td.params.length || clsArgs.length != td.params.length) then
    throw (s!"out-of-line definition for '{tmplCanon}' template parameter count mismatch " ++
      s!"(expected {td.params.length})")
  modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon (attachPrimary td) }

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
    | .enumDecl ed =>
      let baseTy := ed.baseTy.getD (QualType.plain CppType.i32)
      let mut nextV : Int := 0
      let mut consts := st.constEnv.consts
      let mut constTys := st.constEnv.constTys
      for it in ed.items do
        let v := match it.val with
          | some ve => (evalConstInt st.constEnv {} 512 ve).toOption.getD nextV
          | none => nextV
        let nv := normalizeConstForTy st.constEnv baseTy v
        nextV := nv + 1
        if !ed.isScoped then
          consts := consts.insert it.name nv
          constTys := constTys.insert it.name baseTy
        if let some enm := ed.name then
          let qk := String.intercalate "::" (curNs ++ [enm, it.name])
          let mk := manglePath (curNs ++ [enm, it.name])
          consts := consts.insert s!"{enm}::{it.name}" nv |>.insert qk nv |>.insert mk nv
          constTys := constTys.insert s!"{enm}::{it.name}" baseTy |>.insert qk baseTy
      modify fun s =>
        let ce1 := { s.constEnv with consts, constTys }
        match ed.name with
        | some enm =>
          let canon := manglePath (curNs ++ [enm])
          {
            s with
            nsEnums := insertNsMap s.nsEnums nsKey enm canon
            mangleReg := s.mangleReg.recordUserName canon
            constEnv := {
              ce1 with enumBases := ce1.enumBases.insert canon baseTy |>.insert enm baseTy
            }
          }
        | none => { s with constEnv := ce1 }
    | .constexprDecl cd =>
      let canon := manglePath (curNs ++ [cd.name])
      let qual := String.intercalate "::" (curNs ++ [cd.name])
      if let .ok v := evalConstInt st.constEnv {} 1024 cd.init then
        let nv := normalizeConstForTy st.constEnv cd.ty v
        modify fun s => {
          s with
          mangleReg := s.mangleReg.recordUserName canon
          constEnv := {
            s.constEnv with
            consts := s.constEnv.consts.insert cd.name nv |>.insert canon nv |>.insert qual nv
            constTys := s.constEnv.constTys.insert cd.name cd.ty |>.insert canon cd.ty
          }
        }
    | .classDecl cd =>
      let canon := manglePath (curNs ++ [cd.name])
      modify fun s => Id.run do
        let mut s1 := {
          s with
          nsClasses := insertNsMap s.nsClasses nsKey cd.name canon
          concreteClasses := if cd.isForwardDecl then s.concreteClasses
            else s.concreteClasses.insert canon cd
          concreteClassNs := s.concreteClassNs.insert canon curNs
          mangleReg := s.mangleReg.recordUserName canon
        }
        if !cd.isForwardDecl then
          s1 := { s1 with constEnv := s1.constEnv.registerClassLayout canon cd }
          for c in cd.consts do
            if let .ok v := evalConstInt s1.constEnv {} 1024 c.init then
              let nv := normalizeConstForTy s1.constEnv c.ty v
              s1 := {
                s1 with
                constEnv := {
                  s1.constEnv with
                  consts := s1.constEnv.consts.insert s!"{cd.name}::{c.name}" nv
                    |>.insert s!"{canon}::{c.name}" nv |>.insert s!"{canon}__{c.name}" nv
                  constTys := s1.constEnv.constTys.insert s!"{cd.name}::{c.name}" c.ty
                    |>.insert s!"{canon}::{c.name}" c.ty
                }
              }
          if !cd.templateMethods.isEmpty then
            let ents := buildMemberTmplEntries canon curNs curUsings cd.name cd.templateMethods
            s1 := { s1 with classTmplMethods := s1.classTmplMethods.insert canon ents }
        return s1
    | .fnDecl fd =>
      if fd.qualClass.isNone then
        let canon := if fd.isExternC then fd.name else manglePath (curNs ++ [fd.name])
        let prev := st.concreteFns.getD canon []
        modify fun s => Id.run do
          let mut ce := s.constEnv
          if fd.isConstexpr then
            if let some body := fd.body then
              let ent : ConstEvalFn := {
                name := fd.name, retTy := fd.retTy, params := fd.params, body
              }
              let q := String.intercalate "::" (curNs ++ [fd.name])
              ce := { ce with fns := ce.fns.insert fd.name ent |>.insert canon ent |>.insert q ent }
          return {
            s with
            nsFns := insertNsMap s.nsFns nsKey fd.name canon
            concreteFns := s.concreteFns.insert canon (prev ++ [fd])
            mangleReg := s.mangleReg.recordUserName canon
            constEnv := ce
          }
    | .templateClassDecl tparams specArgs? cd =>
      let canon := manglePath (curNs ++ [cd.name])
      if let some rawSpecArgs := specArgs? then
        let some primCanon :=
          (if st.classTmpls.contains canon then some canon
           else lookupInNsTable st.nsClassTmpls curNs curUsings [cd.name] false)
          | throw s!"specialization of undeclared class template '{cd.name}'"
        let some td := st.classTmpls.get? primCanon
          | throw s!"internal error: missing primary class template '{primCanon}'"
        if tparams.isEmpty then
          -- Explicit class template specialization `template<> struct Foo<...> { ... };`
          let specDef : ClassSpecDef := {
            params := [], specArgs := rawSpecArgs, defNs := curNs, defUsings := curUsings, cd
          }
          let td' := { td with explicitSpecs := td.explicitSpecs ++ [specDef] }
          modify fun s => { s with classTmpls := s.classTmpls.insert primCanon td' }
        else
          -- Partial class template specialization `template<...> struct Foo<...> { ... };`
          MonadExcept.ofExcept (validateTemplateParams cd.name tparams false false false)
          let specDef : ClassSpecDef := {
            params := tparams, specArgs := rawSpecArgs, defNs := curNs, defUsings := curUsings, cd
          }
          let td' := { td with partialSpecs := td.partialSpecs ++ [specDef] }
          modify fun s => { s with classTmpls := s.classTmpls.insert primCanon td' }
      else
        if tparams.isEmpty then
          throw s!"class template '{cd.name}' with empty 'template<>' requires specialization args"
        MonadExcept.ofExcept (validateTemplateParams cd.name tparams true true true)
        if let some prev := st.classTmpls.get? canon then
          if !prev.cd.isForwardDecl && !cd.isForwardDecl then
            throw s!"redefinition of class template '{canon}'"
          if cd.isForwardDecl then continue
          let merged : ClassTemplateDef := {
            prev with params := tparams, cd, defUsings := curUsings
          }
          modify fun s => { s with classTmpls := s.classTmpls.insert canon merged }
        else
          let td : ClassTemplateDef := {
            canonPath := canon, rawName := cd.name, defNs := curNs, defUsings := curUsings
            params := tparams, cd
          }
          modify fun s => {
            s with
            classTmpls := s.classTmpls.insert canon td
            nsClassTmpls := insertNsMap s.nsClassTmpls nsKey cd.name canon
          }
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
      if let some qc := fd.qualClass then
        let clsArgs := specArgs?.getD []
        let oolEntry : OutOfLineTmplMethod := {
          params := tparams, clsArgs, fd, defNs := curNs, defUsings := curUsings
        }
        attachOutOfLineToClass curNs curUsings qc tparams clsArgs
          (fun td => { td with oolMethods := td.oolMethods ++ [oolEntry] })
          (fun sp => { sp with oolMethods := sp.oolMethods ++ [oolEntry] })
      else if tparams.isEmpty then
        -- Explicit function template specialization `template<> Ret fn<...>(...)` or `fn(...)`
        let canon := manglePath (curNs ++ [fd.name])
        let some primCanon :=
          (if st.fnTmpls.contains canon then some canon
           else lookupInNsTable st.nsFnTmpls curNs curUsings [fd.name] false)
          | throw s!"explicit specialization of undeclared function template '{fd.name}'"
        let spec : FnSpecDef := {
          canonPath := primCanon, rawName := fd.name, defNs := curNs, defUsings := curUsings
          specArgs?, fd
        }
        let prev := st.fnSpecs.getD primCanon []
        modify fun s => { s with fnSpecs := s.fnSpecs.insert primCanon (prev ++ [spec]) }
      else if specArgs?.isSome then
        throw (s!"partial specialization of function template '{fd.name}' is forbidden in C++ " ++
          "(use function template overloading instead)")
      else
        MonadExcept.ofExcept (validateTemplateParams fd.name tparams false true true)
        let canon := manglePath (curNs ++ [fd.name])
        let prev := st.fnTmpls.getD canon []
        let matchIdx? := prev.findIdx? fun old => sameRawFnTmplSig old.params tparams old.fd fd
        let updated ← match matchIdx? with
          | some idx =>
            let old := prev[idx]!
            if old.fd.body.isSome && fd.body.isSome then
              throw s!"redefinition of function template '{canon}'"
            else if fd.body.isSome then
              let merged : FnTemplateDef := {
                old with defNs := curNs, defUsings := curUsings, params := tparams, fd
              }
              pure (prev.set idx merged)
            else
              pure prev
          | none =>
            let ftd : FnTemplateDef := {
              canonPath := canon, rawName := fd.name, defNs := curNs, defUsings := curUsings
              params := tparams, fd, ovIdx := prev.length
            }
            pure (prev ++ [ftd])
        modify fun s => {
          s with
          fnTmpls := s.fnTmpls.insert canon updated
          nsFnTmpls := insertNsMap s.nsFnTmpls nsKey fd.name canon
        }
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

private def mergeOutOfLineMethod (ms : List MethodDecl) (fd : FnDecl) : List MethodDecl := Id.run do
  let mut matched := false
  let mut out : List MethodDecl := []
  for m in ms do
    if !matched && m.name == fd.name && m.params.length == fd.params.length && m.body.isNone then
      matched := true
      out := out ++ [{
        m with
        retTy := fd.retTy, params := fd.params, body := fd.body
        isInline := true, isConst := m.isConst || fd.isConstMethod
        isConstexpr := m.isConstexpr || fd.isConstexpr
        pragmas := m.pragmas ++ fd.pragmas
      }]
    else
      out := out ++ [m]
  if !matched then
    out := out ++ [{
      name := fd.name, retTy := fd.retTy, params := fd.params, body := fd.body
      access := .public_, isConst := fd.isConstMethod, isStatic := fd.isStatic
      isInline := true, isConstexpr := fd.isConstexpr, pragmas := fd.pragmas
    }]
  return out

private def mkClassMiniEnv (defNs : List String) (localName : String) (isUnion : Bool)
    (clsCanon : String) (fields : List CppFieldDecl)
    (isConstThis : Bool) (params : List ParamDecl) : MiniTypeEnv := Id.run do
  let (fp, fg) := instFullPath defNs localName
  let mut locs : Std.HashMap String QualType := {}
  let thisInner : QualType := {
    ty := if isUnion then .unionTag fp fg else .structTag fp fg
    isConst := isConstThis
  }
  locs := locs.insert "this" (QualType.plain (.ptr thisInner))
  for f in fields do
    if let some fnm := f.name then
      locs := locs.insert fnm { f.ty with isConst := isConstThis || f.ty.isConst }
  for p in params do
    if let some pnm := p.name then locs := locs.insert pnm p.ty
  return { locals := locs, enclosingClass? := some clsCanon }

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
  private partial def evalMonoConstInt (curNs : List String) (usings : ScopeUsings)
      (extraLocs : Std.HashMap String Int) (e : CppExpr) : MonoM Int := do
    let e' ← prepareConstExpr curNs usings e
    let st ← get
    MonadExcept.ofExcept (evalConstInt st.constEnv extraLocs 2048 e')

  private partial def prepareConstExpr (curNs : List String) (usings : ScopeUsings)
      (e : CppExpr) : MonoM CppExpr := do
    match e with
    | .sizeofTy ty => pure (.sizeofTy (← normalizeQualType curNs usings ty true))
    | .alignofTy ty => pure (.alignofTy (← normalizeQualType curNs usings ty true))
    | .offsetof ty fld => pure (.offsetof (← normalizeQualType curNs usings ty true) fld)
    | .sizeofPack nm =>
      throw s!"'sizeof...({nm})' is only valid inside a variadic template"
    | .packExpand _ =>
      throw "parameter pack expansion '...' is only valid inside a variadic template"
    | .foldExpr _ _ _ _ =>
      throw "fold expression is only valid inside a variadic template"
    | .cast ty s =>
      pure (.cast (← normalizeQualType curNs usings ty true) (← prepareConstExpr curNs usings s))
    | .staticCast ty s =>
      pure (.staticCast (← normalizeQualType curNs usings ty true)
        (← prepareConstExpr curNs usings s))
    | .reinterpretCast ty s =>
      pure (.reinterpretCast (← normalizeQualType curNs usings ty true)
        (← prepareConstExpr curNs usings s))
    | .unary op s => pure (.unary op (← prepareConstExpr curNs usings s))
    | .binary op l r =>
      pure (.binary op (← prepareConstExpr curNs usings l) (← prepareConstExpr curNs usings r))
    | .ternary c t f =>
      pure (.ternary (← prepareConstExpr curNs usings c)
        (← prepareConstExpr curNs usings t) (← prepareConstExpr curNs usings f))
    | .templateQualVar path isG targs tail =>
      if let some bExpr ← tryEvalBuiltinTypeTrait curNs usings path targs tail then
        return bExpr
      let (instPath, instIsG) ← resolveTemplateClassApp curNs usings path isG targs
      pure (.qualVar (instPath ++ tail) instIsG)
    | .templateCall path isG targs tail args =>
      let e' ← monoExpr curNs usings {} (.templateCall path isG targs tail args)
      pure e'
    | .call fn isG args =>
      pure (.call fn isG (← args.mapM (prepareConstExpr curNs usings)))
    | other => pure other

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
    | .unionTag _ _ | .enumTag _ _ => pure qt

  /-- Immediate instantiation-time `if constexpr` dead-branch pruning & `static_assert` checking
  BEFORE scanning instantiated bodies for nested instantiations. -/
  private partial def pruneIfConstexprStmtList (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String Int) (stmts : List CppStmt) :
      MonoM (List CppStmt × Std.HashMap String Int) := do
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
      (constLocs : Std.HashMap String Int) (s : CppStmt) :
      MonoM (CppStmt × Std.HashMap String Int) := do
    match s with
    | .empty => pure (.empty, constLocs)
    | .block ss =>
      let (ss', _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      pure (.block ss', constLocs)
    | .ifConstexprStmt cond thn els? =>
      let vc ← evalMonoConstInt curNs usings constLocs cond
      if vc != 0 then
        let (thn', _) ← pruneIfConstexprStmt curNs usings constLocs thn
        pure (wrapScopedBranchMono thn', constLocs)
      else match els? with
        | some els =>
          let (els', _) ← pruneIfConstexprStmt curNs usings constLocs els
          pure (wrapScopedBranchMono els', constLocs)
        | none => pure (.empty, constLocs)
    | .staticAssertStmt cond msg =>
      let vc ← evalMonoConstInt curNs usings constLocs cond
      if vc == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.staticAssertStmt (.intLit 1 .none true) msg, constLocs)
    | .decl ty nm (.expr e) =>
      if ty.isConst then
        let res? ← try
          let v ← evalMonoConstInt curNs usings constLocs e
          pure (some v)
        catch _ => pure none
        if let some v := res? then
          return (s, constLocs.insert nm v)
      pure (s, constLocs.erase nm)
    | .autoDecl ty nm e =>
      if ty.isConst && ty.ty == .auto then
        let res? ← try
          let v ← evalMonoConstInt curNs usings constLocs e
          pure (some v)
        catch _ => pure none
        if let some v := res? then
          return (s, constLocs.insert nm v)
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
    if explicitHits.length > 1 then
      throw (s!"duplicate explicit specialization of class template '{td.canonPath}' " ++
        s!"for '{ppInstantiation td.canonPath canonArgs}'")
    if let [es] := explicitHits then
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
      match matchClassPartialSpec st.mangleReg.instOrigin (resolveTmpl ps.defNs ps.defUsings)
          st.constEnv ps.params ps.specArgs canonArgs with
      | .ok binds => partialHits := partialHits ++ [(ps, binds)]
      | .error _ => pure ()
    match partialHits with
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
      let winners := partialHits.filter fun (psA, _) =>
        partialHits.all fun (psB, _) =>
          (psA.specArgs == psB.specArgs && psA.params == psB.params) ||
          isMoreSpecializedClassSpec st.mangleReg.instOrigin
            (resolveTmpl psA.defNs psA.defUsings) st.constEnv
            psA.params psA.specArgs psB.params psB.specArgs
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
          {
            s with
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
    -- Normalize class typeAliases and static constexprs first
    let mut clsUsings := sel.defUsings
    let mut normAliases : List (String × QualType) := []
    for (anm, aty) in cdSub.typeAliases do
      let nty ← normalizeQualType sel.defNs clsUsings aty false
      normAliases := normAliases ++ [(anm, nty)]
      clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert anm nty }
    let mut clsConstLocs : Std.HashMap String Int := {}
    let mut normConsts : List ConstexprDecl := []
    for c in cdSub.consts do
      let cty ← normalizeQualType sel.defNs clsUsings c.ty false
      let cInit ← prepareConstExpr sel.defNs clsUsings c.init
      let v ← evalMonoConstInt sel.defNs clsUsings clsConstLocs cInit
      let stC ← get
      let nv := normalizeConstForTy stC.constEnv cty v
      clsConstLocs := clsConstLocs.insert c.name nv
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
    let mut mergedMethods := cdSub.methods
    for om in sel.oolMethods do
      let oEnv :=
        if sel.oolBindMode then sel.substEnv
        else buildSubstEnvFromArgs om.params canonArgs (some (td.rawName, fp, sel.cd.isUnion))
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
      methods := deletedMethods, staticAsserts := [], templateMethods := []
    }
    modify fun s => {
      s with
      emittedClassDecls := s.emittedClassDecls.insert canonName prelimCd
      constEnv := s.constEnv.registerClassLayout canonName prelimCd
      lazyClassMethods := s.lazyClassMethods.insert canonName lazyEntries
    }
    if !cdSub.templateMethods.isEmpty then
      let ents :=
        buildMemberTmplEntries canonName td.defNs clsUsings localName cdSub.templateMethods
      modify fun s => { s with classTmplMethods := s.classTmplMethods.insert canonName ents }
    let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
      mkClassMiniEnv td.defNs localName sel.cd.isUnion canonName normFields isC ps
    let normFieldDefaults ← cdSub.fieldDefaults.mapM fun (nm, e) => do
      pure (nm, ← monoExpr sel.defNs clsUsings (mkMini false []) e)
    let normNested ← cdSub.nestedDecls.mapM fun nd =>
      monoNestedDecl sel.defNs clsUsings nd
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
      let oEnv :=
        if sel.oolBindMode then sel.substEnv
        else buildSubstEnvFromArgs oc.params canonArgs (some (td.rawName, fp, sel.cd.isUnion))
      let cSub ← MonadExcept.ofExcept (substCtorDecl oEnv localName oc.ctor)
      let cFinal ← monoCtorDecl oc.defNs clsUsings clsConstLocs (mkMini false) cSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineCtor [localName] cFinal)]
    for odt in sel.oolDtors do
      let oEnv :=
        if sel.oolBindMode then sel.substEnv
        else buildSubstEnvFromArgs odt.params canonArgs (some (td.rawName, fp, sel.cd.isUnion))
      let dSub ← MonadExcept.ofExcept (substDtorDecl oEnv localName odt.dtor)
      let dFinal ← monoDtorDecl odt.defNs clsUsings clsConstLocs (mkMini false []) dSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineDtor [localName] dFinal)]
    for oa in sel.oolAssigns do
      let oEnv :=
        if sel.oolBindMode then sel.substEnv
        else buildSubstEnvFromArgs oa.params canonArgs (some (td.rawName, fp, sel.cd.isUnion))
      let aSub ← MonadExcept.ofExcept (substAssignOpDecl oEnv localName oa.aop)
      let aFinal ← monoAssignOpDecl oa.defNs clsUsings clsConstLocs (mkMini false) aSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineAssignOp [localName] aFinal)]
    for oop in sel.oolOps do
      let oEnv :=
        if sel.oolBindMode then sel.substEnv
        else buildSubstEnvFromArgs oop.params canonArgs (some (td.rawName, fp, sel.cd.isUnion))
      let opSub ← MonadExcept.ofExcept (substOperatorDecl oEnv oop.od)
      let opFinal ←
        monoOperatorDecl oop.defNs clsUsings clsConstLocs (mkMini opSub.isConst) opSub
      let opDecl := CppDecl.operatorDecl { opFinal with qualClass := some [localName] }
      oolDecls := oolDecls ++ [(td.defNs, opDecl)]
    for ent in lazyEntries do
      if ent.md.isVirtual || ent.md.isOverride || ent.md.isFinal || ent.md.isPureVirtual then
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
            name := localName, retTy := finalFd.retTy, params := finalFd.params, body := bd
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
      (canonArgs : List CanonTemplateArg) : MonoM String := do
    let baseMeth := mangleTemplateInst ent.md.name canonArgs
    let methInstName := if ent.ovIdx == 0 then baseMeth else s!"{baseMeth}__ov{ent.ovIdx}"
    let st0 ← get
    let seenSet := st0.instMemberMethods.getD ent.clsCanon {}
    if seenSet.contains methInstName then
      return methInstName
    if st0.instStack.length >= maxInstDepth then
      throw (s!"template instantiation depth limit ({maxInstDepth}) exceeded " ++
        s!"in member '{ent.md.name}'")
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
    let mdFinal ← monoMethodDecl ent.clsDefNs ent.clsDefUsings {} mkMini mdNamed
    modify fun s =>
      let prevExtra := s.extraClassMethods.getD ent.clsCanon []
      let updEmitted := match s.emittedClassDecls.get? ent.clsCanon with
        | some cd =>
          s.emittedClassDecls.insert ent.clsCanon { cd with methods := cd.methods ++ [mdFinal] }
        | none => s.emittedClassDecls
      {
        s with
        instStack := s.instStack.tail
        extraClassMethods := s.extraClassMethods.insert ent.clsCanon (prevExtra ++ [mdFinal])
        emittedClassDecls := updEmitted
      }
    pure methInstName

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
      (argTys : List (Option QualType)) : MonoM (List String × String) := do
    let st ← get
    let resolveTmpl (defNs : List String) (defU : ScopeUsings) (p : List String) (isG : Bool) :
        Option String :=
      lookupInNsTable st.nsClassTmpls defNs defU p isG
    let mut viable : List (FnTemplateDef × List CanonTemplateArg) := []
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
        let dctx := mkDeduceCtx ftd.params stNow.mangleReg.instOrigin
          (resolveTmpl ftd.defNs ftd.defUsings) stNow.constEnv
        match deduceFnTemplateBindings dctx ftd.params explicitCanon ftd.fd.params argTys with
        | .error err => lastErr := err; continue
        | .ok binds =>
          let finRes : Except String (List CanonTemplateArg) ← try
            let fin ← finalizeDeducedArgs ftd.canonPath ftd.defNs ftd.defUsings ftd.params binds
            pure (.ok fin)
          catch err => pure (.error err)
          match finRes with
          | .error err => lastErr := err; continue
          | .ok fullArgs => viable := viable ++ [(ftd, fullArgs)]
    match viable with
    | [] => throw lastErr
    | [(winner, args)] => instantiateFnTemplate winner args
    | _ =>
      let stNow ← get
      let winners := viable.filter fun (fA, _) =>
        viable.all fun (fB, _) =>
          (fA.fd == fB.fd && fA.params == fB.params) ||
          isMoreSpecializedFn stNow.mangleReg.instOrigin
            (resolveTmpl fA.defNs fA.defUsings) stNow.constEnv
            fA.params fA.fd.params fB.params fB.fd.params
      match winners with
      | [(w, args)] => instantiateFnTemplate w args
      | _ =>
        let nm := (cands.head?.map (·.canonPath)).getD "<template>"
        throw s!"ambiguous call to overloaded function template '{nm}'"

  private partial def monoMethodDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String Int) (mkMini : List ParamDecl → MiniTypeEnv)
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
      (constLocs : Std.HashMap String Int) (mkMini : List ParamDecl → MiniTypeEnv)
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
      (constLocs : Std.HashMap String Int) (mEnv : MiniTypeEnv) (dt : DtorDecl) :
      MonoM DtorDecl := do
    let body'? ← dt.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings mEnv ssP
      pure ssM
    pure { dt with body := body'? }

  private partial def monoAssignOpDecl (curNs : List String) (usings : ScopeUsings)
      (constLocs : Std.HashMap String Int) (mkMini : List ParamDecl → MiniTypeEnv)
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
      (constLocs : Std.HashMap String Int) (mkMini : List ParamDecl → MiniTypeEnv)
      (od : OperatorDecl) : MonoM OperatorDecl := do
    let retTy' ← normalizeQualType curNs usings od.retTy false
    let params' ← od.params.mapM fun p => do
      pure { p with ty := ← normalizeQualType curNs usings p.ty false }
    let body'? ← od.body.mapM fun ss => do
      let (ssP, _) ← pruneIfConstexprStmtList curNs usings constLocs ss
      let (ssM, _) ← monoStmtList curNs usings (mkMini params') ssP
      pure ssM
    pure { od with retTy := retTy', params := params', body := body'? }

  private partial def monoNestedDecl (curNs : List String) (usings : ScopeUsings)
      (d : CppDecl) : MonoM CppDecl := do
    match d with
    | .classDecl cd =>
      let flds' ← cd.fields.mapM fun f => do
        let fty ← normalizeQualType curNs usings f.ty false
        let bw'? ← match f.bitWidth, f.bitWidthExpr with
          | some w, _ => pure (some w)
          | none, some we =>
            let v ← evalMonoConstInt curNs usings {} we
            if v < 0 then throw s!"negative bitfield width ({v})"
            pure (some v.toNat)
          | none, none => pure none
        pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }
      pure (.classDecl { cd with fields := flds' })
    | .typedefDecl anm aty =>
      pure (.typedefDecl anm (← normalizeQualType curNs usings aty false))
    | other => pure other

  /-- Monomorphize an expression in concrete/instantiated scope `(curNs, usings, mEnv)`. -/
  private partial def monoExpr (curNs : List String) (usings : ScopeUsings)
      (mEnv : MiniTypeEnv) (e : CppExpr) : MonoM CppExpr := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .thisExpr | .var _ | .qualVar _ _ =>
      pure e
    | .sizeofPack nm =>
      throw s!"'sizeof...({nm})' is only valid inside a variadic template"
    | .packExpand _ =>
      throw "parameter pack expansion '...' is only valid inside a variadic template"
    | .foldExpr _ _ _ _ =>
      throw "fold expression is only valid inside a variadic template"
    | .cast ty s =>
      pure (.cast (← normalizeQualType curNs usings ty false) (← monoExpr curNs usings mEnv s))
    | .staticCast ty s =>
      pure (.staticCast (← normalizeQualType curNs usings ty false)
        (← monoExpr curNs usings mEnv s))
    | .reinterpretCast ty s =>
      pure (.reinterpretCast (← normalizeQualType curNs usings ty false)
        (← monoExpr curNs usings mEnv s))
    | .sizeofTy ty => pure (.sizeofTy (← normalizeQualType curNs usings ty false))
    | .sizeofExpr s => pure (.sizeofExpr (← monoExpr curNs usings mEnv s))
    | .alignofTy ty => pure (.alignofTy (← normalizeQualType curNs usings ty false))
    | .offsetof ty fld => pure (.offsetof (← normalizeQualType curNs usings ty false) fld)
    | .unary op s => pure (.unary op (← monoExpr curNs usings mEnv s))
    | .binary op l r =>
      pure (.binary op (← monoExpr curNs usings mEnv l) (← monoExpr curNs usings mEnv r))
    | .ternary c t f =>
      pure (.ternary (← monoExpr curNs usings mEnv c)
        (← monoExpr curNs usings mEnv t) (← monoExpr curNs usings mEnv f))
    | .field b fld => pure (.field (← monoExpr curNs usings mEnv b) fld)
    | .arrow p fld => pure (.arrow (← monoExpr curNs usings mEnv p) fld)
    | .index a i => pure (.index (← monoExpr curNs usings mEnv a) (← monoExpr curNs usings mEnv i))
    | .callExpr callee args =>
      pure (.callExpr (← monoExpr curNs usings mEnv callee)
        (← args.mapM (monoExpr curNs usings mEnv)))
    | .ctorCall ty args =>
      pure (.ctorCall (← normalizeQualType curNs usings ty false)
        (← args.mapM (monoExpr curNs usings mEnv)))
    | .stdMove s => pure (.stdMove (← monoExpr curNs usings mEnv s))
    | .stdCall fn tys args =>
      let tys' ← tys.mapM fun t => normalizeQualType curNs usings t false
      pure (.stdCall fn tys' (← args.mapM (monoExpr curNs usings mEnv)))
    | .optSome ty? v =>
      let ty'? ← ty?.mapM fun t => normalizeQualType curNs usings t false
      pure (.optSome ty'? (← monoExpr curNs usings mEnv v))
    | .optNone ty? => pure (.optNone (← ty?.mapM fun t => normalizeQualType curNs usings t false))
    | .expOk o? er? v? =>
      let o'? ← o?.mapM fun t => normalizeQualType curNs usings t false
      let er'? ← er?.mapM fun t => normalizeQualType curNs usings t false
      pure (.expOk o'? er'? (← v?.mapM (monoExpr curNs usings mEnv)))
    | .expErr o? er? v =>
      let o'? ← o?.mapM fun t => normalizeQualType curNs usings t false
      let er'? ← er?.mapM fun t => normalizeQualType curNs usings t false
      pure (.expErr o'? er'? (← monoExpr curNs usings mEnv v))
    | .spanMake ty? p l =>
      let ty'? ← ty?.mapM fun t => normalizeQualType curNs usings t false
      pure (.spanMake ty'? (← monoExpr curNs usings mEnv p) (← monoExpr curNs usings mEnv l))
    | .tupleLit es => pure (.tupleLit (← es.mapM (monoExpr curNs usings mEnv)))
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
      let args' ← args.mapM (monoExpr curNs usings mEnv)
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
      -- Case 2: Function template call with explicit template args (`fn<u32, 16>(...)`)
      if tail.isEmpty then
        if let some fnCanon := lookupInNsTable st.nsFnTmpls curNs usings path isG then
          let cands := st.fnTmpls.getD fnCanon []
          let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
          let (fNs, fLocal) ← selectAndInstantiateFnTemplate curNs usings cands targs argTys
          let (fp, fg) := instFullPath fNs fLocal
          return .call fp fg args'
        -- Case 3: Unqualified member template call inside a class method (`for_each<F>(f)`)
        if !isG && path.length == 1 then
          if let some clsCanon := mEnv.enclosingClass? then
            let methNm := path.head!
            let ents := (st.classTmplMethods.getD clsCanon []).filter (·.md.name == methNm)
            if !ents.isEmpty then
              let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
              let mInst ← selectAndInstantiateMemberTemplate curNs usings ents targs argTys
              return .call [mInst] false args'
      throw s!"unknown template '{String.intercalate "::" path}' in template call"
    | .methodTemplateCall obj isArrow meth targs args =>
      let obj' ← monoExpr curNs usings mEnv obj
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      let recvTy? := inferMiniExprTy st curNs usings mEnv obj'
      let clsTy? := recvTy?.bind fun rt =>
        if isArrow then
          match rt.stripRef.ty with
          | .ptr inner | .uniquePtr inner => some inner
          | _ => none
        else some rt.stripRef
      let some clsCanon := clsTy?.bind (resolveClassNameCanon? st curNs usings)
        | throw s!"cannot determine class type for member template call '{meth}<...>'"
      let ents := (st.classTmplMethods.getD clsCanon []).filter (·.md.name == meth)
      if ents.isEmpty then
        throw s!"class '{clsCanon}' has no member function template '{meth}'"
      let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
      let mInst ← selectAndInstantiateMemberTemplate curNs usings ents targs argTys
      if isArrow then pure (.arrowMethodCall obj' mInst args')
      else pure (.methodCall obj' mInst args')
    | .methodCall obj meth args =>
      let obj' ← monoExpr curNs usings mEnv obj
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      if let some rt := inferMiniExprTy st curNs usings mEnv obj' then
        if let some clsCanon := resolveClassNameCanon? st curNs usings rt then
          ensureLazyClassMethod clsCanon meth
          let st1 ← get
          let ents := (st1.classTmplMethods.getD clsCanon []).filter (·.md.name == meth)
          if !ents.isEmpty then
            let hasConcrete := ((lookupClassDeclAny? st1 clsCanon).map (·.methods) |>.getD []).any
              (·.name == meth)
            if !hasConcrete then
              let argTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
              let mInst ← selectAndInstantiateMemberTemplate curNs usings ents [] argTys
              return .methodCall obj' mInst args'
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
          if let some clsCanon := resolveClassNameCanon? st curNs usings inner then
            ensureLazyClassMethod clsCanon meth
            let st1 ← get
            let ents := (st1.classTmplMethods.getD clsCanon []).filter (·.md.name == meth)
            if !ents.isEmpty then
              let hasConcrete := ((lookupClassDeclAny? st1 clsCanon).map (·.methods) |>.getD []).any
                (·.name == meth)
              if !hasConcrete then
                let argTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
                let mInst ← selectAndInstantiateMemberTemplate curNs usings ents [] argTys
                return .arrowMethodCall ptr' mInst args'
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
          if st.lazyClassMethods.contains (manglePath clsPath) then some (manglePath clsPath)
          else lookupInNsTable st.nsClasses curNs usings clsPath isG
        if let some cc := clsCanon? then
          ensureLazyClassMethod cc mNm
      -- Check if an enclosing class has a lazy regular method or member template with this name
      if !isG && fnPath.length == 1 then
        if let some clsCanon := mEnv.enclosingClass? then
          let methNm := fnPath.head!
          ensureLazyClassMethod clsCanon methNm
          let st1 ← get
          let ents := (st1.classTmplMethods.getD clsCanon []).filter (·.md.name == methNm)
          if !ents.isEmpty then
            let hasConcrete := ((lookupClassDeclAny? st1 clsCanon).map (·.methods) |>.getD []).any
              (·.name == methNm)
            if !hasConcrete then
              let argTys := args'.map (inferMiniExprTy st1 curNs usings mEnv)
              let mInst ← selectAndInstantiateMemberTemplate curNs usings ents [] argTys
              return .call [mInst] false args'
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
          let cands := st2.fnTmpls.getD fnCanon []
          let argTys := args'.map (inferMiniExprTy st2 curNs usings mEnv)
          let (fNs, fLocal) ← selectAndInstantiateFnTemplate curNs usings cands [] argTys
          let (fp, fg) := instFullPath fNs fLocal
          return .call fp fg args'
      pure (.call fnPath isG args')

  private partial def selectAndInstantiateMemberTemplate (curNs : List String)
      (usings : ScopeUsings) (ents : List MemberTmplEntry) (rawExplicitArgs : List TemplateArg)
      (argTys : List (Option QualType)) : MonoM String := do
    let st ← get
    let resolveTmpl (defNs : List String) (defU : ScopeUsings) (p : List String) (isG : Bool) :
        Option String :=
      lookupInNsTable st.nsClassTmpls defNs defU p isG
    let mut viable : List (MemberTmplEntry × List CanonTemplateArg) := []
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
        let dctx := mkDeduceCtx ent.tparams stNow.mangleReg.instOrigin
          (resolveTmpl ent.clsDefNs ent.clsDefUsings) stNow.constEnv
        match deduceFnTemplateBindings dctx ent.tparams explicitCanon ent.md.params argTys with
        | .error err => lastErr := err; continue
        | .ok binds =>
          let finRes : Except String (List CanonTemplateArg) ← try
            pure (.ok (← finalizeDeducedArgs ent.md.name ent.clsDefNs ent.clsDefUsings
              ent.tparams binds))
          catch err => pure (.error err)
          match finRes with
          | .error err => lastErr := err; continue
          | .ok fullArgs => viable := viable ++ [(ent, fullArgs)]
    match viable with
    | [] => throw lastErr
    | [(w, args)] => instantiateMemberTemplate w args
    | _ =>
      let stNow ← get
      let winners := viable.filter fun (eA, _) =>
        viable.all fun (eB, _) =>
          (eA.md == eB.md && eA.tparams == eB.tparams) ||
          isMoreSpecializedFn stNow.mangleReg.instOrigin
            (resolveTmpl eA.clsDefNs eA.clsDefUsings) stNow.constEnv
            eA.tparams eA.md.params eB.tparams eB.md.params
      match winners with
      | [(w, args)] => instantiateMemberTemplate w args
      | _ => throw s!"ambiguous call to member function template '{(ents.head!.md.name)}'"

  private partial def monoLVal (curNs : List String) (usings : ScopeUsings) (mEnv : MiniTypeEnv)
      (lv : CppLVal) : MonoM CppLVal := do
    match lv with
    | .var _ => pure lv
    | .deref p => pure (.deref (← monoExpr curNs usings mEnv p))
    | .arrow p fld => pure (.arrow (← monoExpr curNs usings mEnv p) fld)
    | .index a i => pure (.index (← monoExpr curNs usings mEnv a) (← monoExpr curNs usings mEnv i))
    | .dot b fld => pure (.dot (← monoLVal curNs usings mEnv b) fld)
    | .exprDot b fld => pure (.exprDot (← monoExpr curNs usings mEnv b) fld)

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
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ => pure (s, mEnv)
    | .block ss =>
      let (ss', _) ← monoStmtList curNs usings mEnv ss
      pure (.block ss', mEnv)
    | .decl ty nm init =>
      let ty' ← normalizeQualType curNs usings ty false
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← monoExpr curNs usings mEnv e))
        | .ctorArgs as => pure (CppInitVal.ctorArgs (← as.mapM (monoExpr curNs usings mEnv)))
      pure (.decl ty' nm init', { mEnv with locals := mEnv.locals.insert nm ty' })
    | .autoDecl ty nm init =>
      let ty' ← normalizeQualType curNs usings ty false
      let init' ← monoExpr curNs usings mEnv init
      let st ← get
      let mEnv' := match inferMiniExprTy st curNs usings mEnv init' with
        | some inf => { mEnv with locals := mEnv.locals.insert nm (applyAutoQual ty' inf) }
        | none => mEnv
      pure (.autoDecl ty' nm init', mEnv')
    | .structBindDecl isC isR vars init =>
      let init' ← monoExpr curNs usings mEnv init
      pure (.structBindDecl isC isR vars init', mEnv)
    | .ctorDecl ty nm args =>
      let ty' ← normalizeQualType curNs usings ty false
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      pure (.ctorDecl ty' nm args', { mEnv with locals := mEnv.locals.insert nm ty' })
    | .assign lv op? rhs =>
      pure (.assign (← monoLVal curNs usings mEnv lv) op? (← monoExpr curNs usings mEnv rhs), mEnv)
    | .incDec lv isInc => pure (.incDec (← monoLVal curNs usings mEnv lv) isInc, mEnv)
    | .exprStmt e => pure (.exprStmt (← monoExpr curNs usings mEnv e), mEnv)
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
    | .ifStmt c t e? =>
      let c' ← monoExpr curNs usings mEnv c
      let (t', _) ← monoStmt curNs usings mEnv t
      let e'? ← match e? with
        | some els => let (ep, _) ← monoStmt curNs usings mEnv els; pure (some ep)
        | none => pure none
      pure (.ifStmt c' t' e'?, mEnv)
    | .ifConstexprStmt c t e? =>
      let c' ← monoExpr curNs usings mEnv c
      let (t', _) ← monoStmt curNs usings mEnv t
      let e'? ← match e? with
        | some els => let (ep, _) ← monoStmt curNs usings mEnv els; pure (some ep)
        | none => pure none
      pure (.ifConstexprStmt c' t' e'?, mEnv)
    | .whileStmt c b =>
      let c' ← monoExpr curNs usings mEnv c
      let (b', _) ← monoStmt curNs usings mEnv b
      pure (.whileStmt c' b', mEnv)
    | .doWhileStmt b c =>
      let (b', _) ← monoStmt curNs usings mEnv b
      let c' ← monoExpr curNs usings mEnv c
      pure (.doWhileStmt b' c', mEnv)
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
      let (b', _) ← monoStmt curNs usings { mEnv with locals := mEnv.locals.insert v varTy } b
      pure (.rangeFor ty' v r' b', mEnv)
    | .switchStmt sc arms =>
      let sc' ← monoExpr curNs usings mEnv sc
      let arms' ← arms.mapM fun a => do
        let vs' ← a.vals.mapM (monoExpr curNs usings mEnv)
        let (bd', _) ← monoStmtList curNs usings mEnv a.body
        pure { a with vals := vs', body := bd' }
      pure (.switchStmt sc' arms', mEnv)
    | .retStmt vs => pure (.retStmt (← vs.mapM (monoExpr curNs usings mEnv)), mEnv)
    | .labelStmt lbl inner =>
      let (inner', next) ← monoStmt curNs usings mEnv inner
      pure (.labelStmt lbl inner', next)
    | .assumeStmt c => pure (.assumeStmt (← monoExpr curNs usings mEnv c), mEnv)
    | .checkStmt c ln => pure (.checkStmt (← monoExpr curNs usings mEnv c) ln, mEnv)
    | .assertStmt c ln => pure (.assertStmt (← monoExpr curNs usings mEnv c) ln, mEnv)
    | .staticAssertStmt c msg =>
      pure (.staticAssertStmt (← monoExpr curNs usings mEnv c) msg, mEnv)
    | .tryStmt ty nm e =>
      let ty' ← normalizeQualType curNs usings ty false
      let e' ← monoExpr curNs usings mEnv e
      pure (.tryStmt ty' nm e', { mEnv with locals := mEnv.locals.insert nm ty' })
    | .tryVoidStmt e => pure (.tryVoidStmt (← monoExpr curNs usings mEnv e), mEnv)
    | .usingStmt (.typeAlias alias tgt) =>
      let tgt' ← normalizeQualType curNs usings tgt false
      pure (.usingStmt (.typeAlias alias tgt'), mEnv)
    | .usingStmt _ => pure (s, mEnv)
end

/-! ## Phase 3: Monomorphize Concrete Root Declarations & Emit Topological Output -/

private def drainPending : MonoM (List CppDecl × List CppDecl) := do
  let st ← get
  let clsDecls := st.pendingClasses.map fun (ns, d) => wrapInNs ns d
  let fnDecls := st.pendingFns.map fun (ns, d) => wrapInNs ns d
  modify fun s => { s with pendingClasses := [], pendingFns := [] }
  pure (clsDecls, fnDecls)

private def wrapInScope (ns : List String) (inExternC : Bool) (d : CppDecl) : CppDecl :=
  let d1 := if inExternC then .externCDecl [d] else d
  wrapInNs ns d1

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
      let init' ← prepareConstExpr curNs usings cd.init
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++
        [wrapInScope curNs inExternC (.constexprDecl { cd with ty := ty', init := init' })]
    | .staticAssert c msg =>
      let c' ← prepareConstExpr curNs usings c
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.staticAssert c' msg)]
    | .constTable td =>
      let elemTy' ← normalizeQualType curNs usings td.elemTy false
      let lenE'? ← td.lenExpr.mapM (prepareConstExpr curNs usings)
      let init' ← td.init.mapM (prepareConstExpr curNs usings)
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
        let flds' ← cd.fields.mapM fun f => do
          let fty ← normalizeQualType curNs usings f.ty false
          let bw'? ← match f.bitWidth, f.bitWidthExpr with
            | some w, _ => pure (some w)
            | none, some we =>
              let v ← evalMonoConstInt curNs usings {} we
              if v < 0 then throw s!"negative bitfield width ({v}) in '{cd.name}'"
              pure (some v.toNat)
            | none, none => pure none
          pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }
        let aliases' ← cd.typeAliases.mapM fun (a, t) => do
          pure (a, ← normalizeQualType curNs usings t false)
        let consts' ← cd.consts.mapM fun c => do
          pure { c with ty := ← normalizeQualType curNs usings c.ty false
                        init := ← prepareConstExpr curNs usings c.init }
        let sas' ← cd.staticAsserts.mapM fun (c, msg) => do
          pure (← prepareConstExpr curNs usings c, msg)
        let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv :=
          mkClassMiniEnv curNs cd.name cd.isUnion canon flds' isC ps
        let fDefs' ← cd.fieldDefaults.mapM fun (nm, e) => do
          pure (nm, ← monoExpr curNs usings (mkMini false []) e)
        let nested' ← cd.nestedDecls.mapM (monoNestedDecl curNs usings)
        let methods' ← cd.methods.mapM fun m =>
          monoMethodDecl curNs usings {} (mkMini m.isConst) m
        let ctors' ← cd.ctors.mapM fun c => monoCtorDecl curNs usings {} (mkMini false) c
        let dtor'? ← cd.dtor.mapM fun dt => monoDtorDecl curNs usings {} (mkMini false []) dt
        let assigns' ← cd.assignOps.mapM fun a => monoAssignOpDecl curNs usings {} (mkMini false) a
        let ops' ← cd.operators.mapM fun o => monoOperatorDecl curNs usings {} (mkMini o.isConst) o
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
      let initMini : MiniTypeEnv := {
        locals := params'.foldl (fun m p =>
          match p.name with | some nm => m.insert nm p.ty | none => m) {}
      }
      let body'? ← fd.body.mapM fun ss => do
        let (ssM, _) ← monoStmtList curNs usings initMini ss
        pure ssM
      let (pCls, pFns) ← drainPending
      let fd' : FnDecl := { fd with retTy := retTy', params := params', body := body'? }
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.fnDecl fd')]
    | .operatorDecl od =>
      let od' ← monoOperatorDecl curNs usings {} (fun ps => {
        locals := ps.foldl (fun m p =>
          match p.name with | some nm => m.insert nm p.ty | none => m) {}
      }) od
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.operatorDecl od')]
    | .outOfLineCtor qc c =>
      let c' ← monoCtorDecl curNs usings {} (fun ps => {
        locals := ps.foldl (fun m p =>
          match p.name with | some nm => m.insert nm p.ty | none => m) {}
      }) c
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineCtor qc c')]
    | .outOfLineDtor qc dt =>
      let dt' ← monoDtorDecl curNs usings {} {} dt
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineDtor qc dt')]
    | .outOfLineAssignOp qc a =>
      let a' ← monoAssignOpDecl curNs usings {} (fun ps => {
        locals := ps.foldl (fun m p =>
          match p.name with | some nm => m.insert nm p.ty | none => m) {}
      }) a
      let (pCls, pFns) ← drainPending
      out := out ++ pCls ++ pFns ++ [wrapInScope curNs inExternC (.outOfLineAssignOp qc a')]
    | other =>
      out := out ++ [wrapInScope curNs inExternC other]
  pure out

/-- Patch any concrete or instantiated `ClassDecl`s that received lazily instantiated regular
or member-template methods after their initial emission. -/
private partial def attachLateMemberMethods (extra : Std.HashMap String (List MethodDecl))
    (curNs : List String) (decls : List CppDecl) : List CppDecl :=
  if extra.isEmpty then decls
  else decls.map fun d =>
    match d with
    | .namespaceDecl p inner => .namespaceDecl p (attachLateMemberMethods extra (curNs ++ p) inner)
    | .externCDecl inner => .externCDecl (attachLateMemberMethods extra curNs inner)
    | .classDecl cd =>
      if cd.isForwardDecl then d
      else
        let canon := manglePath (curNs ++ [cd.name])
        match extra.get? canon with
        | none => d
        | some ms =>
          let missing := ms.filter fun m =>
            !cd.methods.any (fun e => e.name == m.name && e.params.length == m.params.length)
          if missing.isEmpty then d
          else .classDecl { cd with methods := cd.methods ++ missing }
    | other => other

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
