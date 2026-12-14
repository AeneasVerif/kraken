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
public import LeanQbe.T.Frontend.C0.Cpp.MonoTemplatesCore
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

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0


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
        let some fnCanon := lookupInNsTable st.nsFnTmpls st.nsUsings curNs usings path isG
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
        let baseScope := inheritBaseClassPruneScope stBase curNs usings baseCls'
        let (aliases', clsUsings0) ←
          normalizeClassAliasesInMono curNs baseU cd.typeAliases
        let outerNs := curNs ++ [cd.name]
        let (consts', nested', clsUsings, clsScope) ←
          monoClassConstsAndNested curNs outerNs cd.name canon clsUsings0 baseScope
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
          let eP ← pruneIfConstexprExpr curNs clsUsings memberScope e
          pure (nm, ← monoExpr curNs clsUsings (mkMini false []) eP)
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
public def monomorphizeTemplates (unit : CppUnit) (realFnPtr : Bool := true)
    (contextParam? : Option (String × QualType) := none) : Except String CppUnit
    := do
  if !unit.decls.any declNeedsMono then
    return unit
  let run : MonoM CppUnit := do
    collectDeclsPhase1 [] unit.decls
    let decls1 ← monoRootDecls [] false unit.decls
    let (remCls, remFns) ← drainPending
    let st ← get
    let allDecls := attachLateMemberMethods st st.extraClassMethods [] (decls1 ++ remCls ++ remFns)
    pure { decls := allDecls }
  let (outUnit, _) ← run.run { constEnv := { realFnPtr }, contextParam := contextParam? }
  pure outUnit

end LeanQbe.T.Frontend.C0.Cpp
