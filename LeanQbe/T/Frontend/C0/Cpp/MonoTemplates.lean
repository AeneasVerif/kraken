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
* Normalizes type aliases, alias templates, and NTTP expressions (`N + 1`, `sizeof(T)`,
  `alignof(T)`, `constexpr` functions) into canonical prefix-free mangled names.
* Performs immediate instantiation-time `if constexpr` dead-branch pruning BEFORE
  scanning instantiated bodies for nested instantiations (so recursive templates like
  `tri_sum<N>` terminate cleanly without hitting recursion depth limits).
* Handles pointer self-recursion via eager forward declarations, member function
  templates (`obj.for_each<F>(f)` and deduced `obj.for_each(f)`), out-of-line
  `template<...> Ret Foo<T, N>::bar(...)` definitions, deferred array/`InplaceVector`/
  bitfield dimensions, and `MiniTypeEnv`-driven function template deduction.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Template Definition & Worklist State -/

private def maxInstDepth : Nat := 64
private def maxTotalInsts : Nat := 4096
private def maxAliasDepth : Nat := 32

private structure OutOfLineTmplMethod where
  params : List TemplateParam
  fd : FnDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

private structure OutOfLineTmplCtor where
  params : List TemplateParam
  ctor : CtorDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

private structure OutOfLineTmplDtor where
  params : List TemplateParam
  dtor : DtorDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

private structure OutOfLineTmplAssign where
  params : List TemplateParam
  aop : AssignOpDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

private structure OutOfLineTmplOp where
  params : List TemplateParam
  od : OperatorDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

private structure ClassTemplateDef where
  canonPath : String
  rawName : String
  defNs : List String
  defUsings : ScopeUsings
  params : List TemplateParam
  cd : ClassDecl
  oolMethods : List OutOfLineTmplMethod := []
  oolCtors : List OutOfLineTmplCtor := []
  oolDtors : List OutOfLineTmplDtor := []
  oolAssigns : List OutOfLineTmplAssign := []
  oolOps : List OutOfLineTmplOp := []
  deriving Inhabited

private structure AliasTemplateDef where
  canonPath : String
  rawName : String
  defNs : List String
  defUsings : ScopeUsings
  params : List TemplateParam
  target : QualType
  deriving Inhabited

private structure FnTemplateDef where
  canonPath : String
  rawName : String
  defNs : List String
  defUsings : ScopeUsings
  params : List TemplateParam
  fd : FnDecl
  deriving Inhabited

private structure MemberTmplEntry where
  clsCanon : String
  clsDefNs : List String
  clsDefUsings : ScopeUsings
  clsLocalName : String
  tparams : List TemplateParam
  md : MethodDecl
  deriving Inhabited

private structure MiniTypeEnv where
  locals : Std.HashMap String QualType := {}
  enclosingClass? : Option String := none
  deriving Inhabited

private structure MonoState where
  classTmpls : Std.HashMap String ClassTemplateDef := {}
  aliasTmpls : Std.HashMap String AliasTemplateDef := {}
  fnTmpls : Std.HashMap String (List FnTemplateDef) := {}
  nsClassTmpls : Std.HashMap String (Std.HashMap String String) := {}
  nsAliasTmpls : Std.HashMap String (Std.HashMap String String) := {}
  nsFnTmpls : Std.HashMap String (Std.HashMap String String) := {}
  nsUsings : Std.HashMap String ScopeUsings := {}
  nsClasses : Std.HashMap String (Std.HashMap String String) := {}
  nsEnums : Std.HashMap String (Std.HashMap String String) := {}
  nsAliases : Std.HashMap String (Std.HashMap String (List String × QualType)) := {}
  nsFns : Std.HashMap String (Std.HashMap String String) := {}
  concreteClasses : Std.HashMap String ClassDecl := {}
  concreteClassNs : Std.HashMap String (List String) := {}
  concreteFns : Std.HashMap String (List FnDecl) := {}
  constEnv : ConstEvalEnv := {}
  mangleReg : MangleRegistry := {}
  instClassCache : Std.HashMap String (List String × String × Bool) := {}
  instFnCache : Std.HashMap String (List String × String) := {}
  inProgress : Std.HashSet String := {}
  needsFwdDecl : Std.HashSet String := {}
  instStack : List String := []
  totalInsts : Nat := 0
  classTmplMethods : Std.HashMap String (List MemberTmplEntry) := {}
  instMemberMethods : Std.HashMap String (Std.HashSet String) := {}
  extraClassMethods : Std.HashMap String (List MethodDecl) := {}
  pendingClasses : List (List String × CppDecl) := []
  pendingFns : List (List String × CppDecl) := []
  emittedClassDecls : Std.HashMap String ClassDecl := {}
  deriving Inhabited

private abbrev MonoM := StateT MonoState (Except String)

/-! ## Scope & Namespace Lookup Helpers -/

private def insertNsMap {α : Type} (m : Std.HashMap String (Std.HashMap String α))
    (nsKey k : String) (v : α) : Std.HashMap String (Std.HashMap String α) :=
  let sub := m.getD nsKey {}
  m.insert nsKey (sub.insert k v)

private def activeUsingsAt (st : MonoState) (curNs : List String) : ScopeUsings :=
  (enclosingNsPrefixes curNs).reverse.foldl (fun acc p =>
    match st.nsUsings.get? (manglePath p) with
    | some u => acc.merge u
    | none => acc) {}

private def lookupInNsTable {α : Type} (tbl : Std.HashMap String (Std.HashMap String α))
    (curNs : List String) (usings : ScopeUsings) (path : List String) (isG : Bool) :
    Option α := Id.run do
  let direct (ns : List String) (nm : String) : Option α :=
    (tbl.get? (manglePath ns)).bind (·.get? nm)
  match path.reverse with
  | [] => return none
  | last :: revInit =>
    let nsRel := revInit.reverse
    if isG then
      return direct nsRel last
    if !nsRel.isEmpty then
      return (enclosingNsPrefixes curNs).findSome? fun pfx => direct (pfx ++ nsRel) last
    if let some symPath := usings.symbolImports.get? last then
      if let some v := direct symPath.dropLast (symPath.getLastD last) then
        return some v
    for pfx in enclosingNsPrefixes curNs do
      if let some v := direct pfx last then
        return some v
    for uns in usings.usingNamespaces do
      if let some v := direct uns last then
        return some v
    return none

private def wrapInNs (ns : List String) (d : CppDecl) : CppDecl :=
  if ns.isEmpty then d else .namespaceDecl ns [d]

private def instFullPath (defNs : List String) (localName : String) : List String × Bool :=
  if defNs.isEmpty then ([localName], false) else (defNs ++ [localName], true)

private def validateTemplateParams (label : String) (params : List TemplateParam)
    (requireTrailingDefaults : Bool) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  let mut sawDef := false
  for tp in params do
    let (nm, hasDef) := match tp with
      | .typeParam n d? => (n, d?.isSome)
      | .nonTypeParam _ n d? => (n, d?.isSome)
    if seen.contains nm then
      throw s!"duplicate template parameter '{nm}' in '{label}'"
    seen := seen.insert nm
    if hasDef then sawDef := true
    else if sawDef && requireTrailingDefaults then
      throw s!"non-trailing default template argument before parameter '{nm}' in '{label}'"

/-! ## Fast-Path Detection -/

mutual
  private partial def typeNeedsMono : CppType → Bool
    | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ => true
    | .ptr e | .ref e | .rvalRef e | .array e _ | .optional e | .span e
    | .uniquePtr e | .boringArray e | .inplaceVector e _ => typeNeedsMono e.ty
    | .expected o er => typeNeedsMono o.ty || typeNeedsMono er.ty
    | .tuple ts => ts.any fun t => typeNeedsMono t.ty
    | .anonAggregate _ flds =>
      flds.any fun f => typeNeedsMono f.ty.ty || f.bitWidthExpr.isSome
    | _ => false

  private partial def exprNeedsMono : CppExpr → Bool
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _ => true
    | .cast t s | .staticCast t s | .reinterpretCast t s => typeNeedsMono t.ty || exprNeedsMono s
    | .sizeofTy t | .alignofTy t | .offsetof t _ => typeNeedsMono t.ty
    | .sizeofExpr s | .unary _ s | .field s _ | .arrow s _ | .stdMove s => exprNeedsMono s
    | .binary _ l r | .index l r => exprNeedsMono l || exprNeedsMono r
    | .ternary c t f => exprNeedsMono c || exprNeedsMono t || exprNeedsMono f
    | .call _ _ as | .tupleLit as => as.any exprNeedsMono
    | .callExpr c as | .methodCall c _ as | .arrowMethodCall c _ as =>
      exprNeedsMono c || as.any exprNeedsMono
    | .ctorCall t as => typeNeedsMono t.ty || as.any exprNeedsMono
    | .stdCall _ ts as => ts.any (fun t => typeNeedsMono t.ty) || as.any exprNeedsMono
    | .optSome t? v => (t?.any fun t => typeNeedsMono t.ty) || exprNeedsMono v
    | .optNone t? => t?.any fun t => typeNeedsMono t.ty
    | .expOk o? e? v? =>
      (o?.any fun t => typeNeedsMono t.ty) || (e?.any fun t => typeNeedsMono t.ty) ||
      (v?.any exprNeedsMono)
    | .expErr o? e? v =>
      (o?.any fun t => typeNeedsMono t.ty) || (e?.any fun t => typeNeedsMono t.ty) ||
      exprNeedsMono v
    | .spanMake t? p l =>
      (t?.any fun t => typeNeedsMono t.ty) || exprNeedsMono p || exprNeedsMono l
    | _ => false

  private partial def lvalNeedsMono : CppLVal → Bool
    | .var _ => false
    | .deref p | .arrow p _ | .exprDot p _ => exprNeedsMono p
    | .index a i => exprNeedsMono a || exprNeedsMono i
    | .dot b _ => lvalNeedsMono b

  private partial def stmtNeedsMono : CppStmt → Bool
    | .block ss => ss.any stmtNeedsMono
    | .decl t _ (.expr e) => typeNeedsMono t.ty || exprNeedsMono e
    | .decl t _ (.ctorArgs as) | .ctorDecl t _ as => typeNeedsMono t.ty || as.any exprNeedsMono
    | .decl t _ .zeroInit => typeNeedsMono t.ty
    | .autoDecl t _ e | .tryStmt t _ e => typeNeedsMono t.ty || exprNeedsMono e
    | .structBindDecl _ _ _ e | .exprStmt e | .assumeStmt e | .checkStmt e _
    | .assertStmt e _ | .staticAssertStmt e _ | .tryVoidStmt e => exprNeedsMono e
    | .assign lv _ r => lvalNeedsMono lv || exprNeedsMono r
    | .incDec lv _ => lvalNeedsMono lv
    | .callStmt tgts _ _ as =>
      as.any exprNeedsMono || tgts.any fun
        | .decl t _ => typeNeedsMono t.ty
        | .lval lv => lvalNeedsMono lv
        | .discard => false
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      exprNeedsMono c || stmtNeedsMono t || (e?.any stmtNeedsMono)
    | .whileStmt c b | .doWhileStmt b c => exprNeedsMono c || stmtNeedsMono b
    | .forStmt i? c? st? b =>
      (i?.any stmtNeedsMono) || (c?.any exprNeedsMono) || (st?.any stmtNeedsMono) || stmtNeedsMono b
    | .rangeFor t _ r b => typeNeedsMono t.ty || exprNeedsMono r || stmtNeedsMono b
    | .switchStmt sc arms =>
      exprNeedsMono sc || arms.any fun a => a.vals.any exprNeedsMono || a.body.any stmtNeedsMono
    | .retStmt vs => vs.any exprNeedsMono
    | .labelStmt _ s => stmtNeedsMono s
    | .usingStmt (.typeAlias _ t) => typeNeedsMono t.ty
    | _ => false

  private partial def declNeedsMono : CppDecl → Bool
    | .templateClassDecl _ _ _ | .templateFnDecl _ _ _ | .templateAliasDecl _ _ _
    | .templateOperatorDecl _ _ _ | .templateOutOfLineCtor _ _ _ _
    | .templateOutOfLineDtor _ _ _ _ | .templateOutOfLineAssignOp _ _ _ _
    | .templateExplicitInst _ _ _ _ => true
    | .namespaceDecl _ ds | .externCDecl ds => ds.any declNeedsMono
    | .usingDecl (.typeAlias _ t) | .typedefDecl _ t => typeNeedsMono t.ty
    | .constexprDecl cd => typeNeedsMono cd.ty.ty || exprNeedsMono cd.init
    | .staticAssert c _ => exprNeedsMono c
    | .constTable td =>
      typeNeedsMono td.elemTy.ty || (td.lenExpr.any exprNeedsMono) || td.init.any exprNeedsMono
    | .fnDecl fd =>
      typeNeedsMono fd.retTy.ty ||
      fd.params.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
      (fd.body.any fun ss => ss.any stmtNeedsMono)
    | .operatorDecl od =>
      typeNeedsMono od.retTy.ty ||
      od.params.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
      (od.body.any fun ss => ss.any stmtNeedsMono)
    | .outOfLineCtor _ c =>
      c.params.any (fun p => typeNeedsMono p.ty.ty) ||
      c.inits.any (fun mi => mi.args.any exprNeedsMono) ||
      (c.body.any fun ss => ss.any stmtNeedsMono)
    | .outOfLineDtor _ dt => dt.body.any fun ss => ss.any stmtNeedsMono
    | .outOfLineAssignOp _ a =>
      typeNeedsMono a.retTy.ty || typeNeedsMono a.param.ty.ty ||
      (a.body.any fun ss => ss.any stmtNeedsMono)
    | .classDecl cd =>
      cd.baseTemplateArgs.isSome || !cd.templateMethods.isEmpty ||
      cd.fields.any (fun f => typeNeedsMono f.ty.ty || f.bitWidthExpr.isSome) ||
      cd.fieldDefaults.any (fun (_, e) => exprNeedsMono e) ||
      cd.typeAliases.any (fun (_, t) => typeNeedsMono t.ty) ||
      cd.consts.any (fun c => typeNeedsMono c.ty.ty || exprNeedsMono c.init) ||
      cd.staticAsserts.any (fun (c, _) => exprNeedsMono c) ||
      cd.nestedDecls.any declNeedsMono ||
      cd.methods.any (fun m => typeNeedsMono m.retTy.ty ||
        m.params.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
        (m.body.any fun ss => ss.any stmtNeedsMono)) ||
      cd.ctors.any (fun c => c.params.any (fun p => typeNeedsMono p.ty.ty) ||
        c.inits.any (fun mi => mi.args.any exprNeedsMono) ||
        (c.body.any fun ss => ss.any stmtNeedsMono)) ||
      (cd.dtor.any fun dt => dt.body.any fun ss => ss.any stmtNeedsMono) ||
      cd.assignOps.any (fun a => typeNeedsMono a.retTy.ty || typeNeedsMono a.param.ty.ty ||
        (a.body.any fun ss => ss.any stmtNeedsMono)) ||
      cd.operators.any (fun o => typeNeedsMono o.retTy.ty ||
        o.params.any (fun p => typeNeedsMono p.ty.ty) ||
        (o.body.any fun ss => ss.any stmtNeedsMono))
    | _ => false
end

/-! ## Phase 1: Collect Template Definitions & Definition-Site Scopes -/

private def attachOutOfLineToClass (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (tparams : List TemplateParam) (clsArgs : List TemplateArg)
    (attach : ClassTemplateDef → ClassTemplateDef) : MonoM Unit := do
  let st ← get
  let some tmplCanon := lookupInNsTable st.nsClassTmpls curNs usings qc false
    | throw s!"unknown class template '{String.intercalate "::" qc}' in out-of-line definition"
  let some td := st.classTmpls.get? tmplCanon
    | throw s!"internal error: missing class template '{tmplCanon}'"
  if tparams.length != td.params.length || clsArgs.length != td.params.length then
    throw (s!"out-of-line definition for '{tmplCanon}' template parameter count mismatch " ++
      s!"(expected {td.params.length})")
  modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon (attach td) }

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
      | .namespaceDirective path isG =>
        let tgt := if isG then path else path
        let u' := {
          prevU with
          usingNamespaces :=
            if prevU.usingNamespaces.contains tgt then prevU.usingNamespaces
            else prevU.usingNamespaces ++ [tgt]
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
            let ents := cd.templateMethods.map fun (mtps, md) => {
              clsCanon := canon, clsDefNs := curNs, clsDefUsings := curUsings
              clsLocalName := cd.name, tparams := mtps, md : MemberTmplEntry
            }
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
      if specArgs?.isSome then
        throw (s!"explicit/partial class template specialization for '{cd.name}' is not yet " ++
          "supported in CPP-TMPL-1 (scheduled for CPP-TMPL-2)")
      MonadExcept.ofExcept (validateTemplateParams cd.name tparams true)
      let canon := manglePath (curNs ++ [cd.name])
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
      MonadExcept.ofExcept (validateTemplateParams alias tparams true)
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
        attachOutOfLineToClass curNs curUsings qc tparams clsArgs fun td =>
          { td with oolMethods := td.oolMethods ++ [{
            params := tparams, fd, defNs := curNs, defUsings := curUsings
          }] }
      else
        if specArgs?.isSome then
          throw (s!"explicit function template specialization for '{fd.name}' is not yet " ++
            "supported in CPP-TMPL-1 (scheduled for CPP-TMPL-2)")
        MonadExcept.ofExcept (validateTemplateParams fd.name tparams false)
        let canon := manglePath (curNs ++ [fd.name])
        let ftd : FnTemplateDef := {
          canonPath := canon, rawName := fd.name, defNs := curNs, defUsings := curUsings
          params := tparams, fd
        }
        let prev := st.fnTmpls.getD canon []
        modify fun s => {
          s with
          fnTmpls := s.fnTmpls.insert canon (prev ++ [ftd])
          nsFnTmpls := insertNsMap s.nsFnTmpls nsKey fd.name canon
        }
    | .templateOutOfLineCtor tparams qc clsArgs ctor =>
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs fun td =>
        { td with oolCtors := td.oolCtors ++ [{
          params := tparams, ctor, defNs := curNs, defUsings := curUsings
        }] }
    | .templateOutOfLineDtor tparams qc clsArgs dtor =>
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs fun td =>
        { td with oolDtors := td.oolDtors ++ [{
          params := tparams, dtor, defNs := curNs, defUsings := curUsings
        }] }
    | .templateOutOfLineAssignOp tparams qc clsArgs aop =>
      attachOutOfLineToClass curNs curUsings qc tparams clsArgs fun td =>
        { td with oolAssigns := td.oolAssigns ++ [{
          params := tparams, aop, defNs := curNs, defUsings := curUsings
        }] }
    | .templateOperatorDecl tparams classArgs? od =>
      if let (some qc, some cArgs) := (od.qualClass, classArgs?) then
        attachOutOfLineToClass curNs curUsings qc tparams cArgs fun td =>
          { td with oolOps := td.oolOps ++ [{
            params := tparams, od, defNs := curNs, defUsings := curUsings
          }] }
      else
        throw "free template operator overloads are not yet supported in C++0"
    | .templateExplicitInst _ _ _ _ =>
      throw "explicit template instantiations are scheduled for CPP-TMPL-2"
    | _ => pure ()

/-! ## Phase 2: Normalization, Instantiation, `if constexpr` Pruning & `MiniTypeEnv` -/

private def buildSubstEnvFromArgs (params : List TemplateParam) (args : List CanonTemplateArg)
    (selfClass? : Option (String × List String × Bool) := none) : SubstEnv := Id.run do
  let mut tmap : Std.HashMap String QualType := {}
  let mut vmap : Std.HashMap String (QualType × Int) := {}
  for (tp, arg) in params.zip args do
    match tp, arg with
    | .typeParam nm _, .typeArg ty => tmap := tmap.insert nm ty
    | .nonTypeParam _ nm _, .valArg ty v => vmap := vmap.insert nm (ty, v)
    | _, _ => pure ()
  return { typeMap := tmap, valMap := vmap, selfClass? }

private def wrapScopedBranchMono : CppStmt → CppStmt
  | .block ss => .block ss
  | .empty => .empty
  | single => .block [single]

private def resolveClassNameCanon? (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qt : QualType) : Option String :=
  match qt.stripRef.ty with
  | .structTag p isG | .unionTag p isG | .named p isG =>
    let k := manglePath p
    if st.concreteClasses.contains k || st.emittedClassDecls.contains k then some k
    else lookupInNsTable st.nsClasses curNs usings p isG
  | _ => none

private def lookupClassDeclAny? (st : MonoState) (clsCanon : String) : Option ClassDecl :=
  (st.emittedClassDecls.get? clsCanon).orElse fun () => st.concreteClasses.get? clsCanon

private def inferMiniExprTy (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (mEnv : MiniTypeEnv) : CppExpr → Option QualType
  | .intLit v suf isDec =>
    match intLitType v suf isDec with
    | .int s w => some (QualType.plain (.int s w))
    | _ => some (QualType.plain CppType.i32)
  | .floatLit _ => some (QualType.plain .f64)
  | .boolLit _ => some (QualType.plain .bool)
  | .nullptr => some (QualType.plain .nullptrTy)
  | .thisExpr => mEnv.locals.get? "this"
  | .var nm =>
    (mEnv.locals.get? nm).orElse fun () =>
      (st.constEnv.constTys.get? nm).orElse fun () =>
        mEnv.enclosingClass?.bind fun clsCanon =>
          (lookupClassDeclAny? st clsCanon).bind fun cd =>
            (cd.fields.find? (·.name == some nm)).map (·.ty)
  | .qualVar path _ =>
    let q := String.intercalate "::" path
    (st.constEnv.constTys.get? q).orElse fun () =>
      st.constEnv.constTys.get? (manglePath path)
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => some ty
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => some (QualType.plain CppType.u64)
  | .unary .deref sub =>
    match inferMiniExprTy st curNs usings mEnv sub with
    | some qt =>
      match qt.stripRef.ty with
      | .ptr inner | .uniquePtr inner => some inner
      | _ => none
    | none => none
  | .unary .addrOf sub =>
    (inferMiniExprTy st curNs usings mEnv sub).map fun qt =>
      QualType.plain (.ptr qt.stripRef)
  | .unary .lognot _ => some (QualType.plain .bool)
  | .unary _ sub => inferMiniExprTy st curNs usings mEnv sub
  | .binary op l _ =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => some (QualType.plain .bool)
    | _ => inferMiniExprTy st curNs usings mEnv l
  | .ternary _ t _ => inferMiniExprTy st curNs usings mEnv t
  | .field base fld =>
    (inferMiniExprTy st curNs usings mEnv base).bind fun bt =>
      (resolveClassNameCanon? st curNs usings bt).bind fun clsCanon =>
        (lookupClassDeclAny? st clsCanon).bind fun cd =>
          (cd.fields.find? (·.name == some fld)).map fun f =>
            { f.ty with isConst := bt.stripRef.isConst || f.ty.isConst }
  | .arrow ptr fld =>
    (inferMiniExprTy st curNs usings mEnv ptr).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inner | .uniquePtr inner =>
        (resolveClassNameCanon? st curNs usings inner).bind fun clsCanon =>
          (lookupClassDeclAny? st clsCanon).bind fun cd =>
            (cd.fields.find? (·.name == some fld)).map fun f =>
              { f.ty with isConst := inner.isConst || f.ty.isConst }
      | _ => none
  | .index arr _ =>
    (inferMiniExprTy st curNs usings mEnv arr).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr e | .array e _ | .span e | .boringArray e | .inplaceVector e _ => some e
      | _ => none
  | .ctorCall ty _ => some ty
  | .stdMove sub => inferMiniExprTy st curNs usings mEnv sub
  | .optSome (some t) _ | .optNone (some t) => some (QualType.plain (.optional t))
  | .optSome none v => (inferMiniExprTy st curNs usings mEnv v).map fun t =>
      QualType.plain (.optional { t.stripRef with isConst := false })
  | .expOk (some o) (some er) _ | .expErr (some o) (some er) _ =>
    some (QualType.plain (.expected o er))
  | .spanMake (some t) _ _ => some (QualType.plain (.span t))
  | .spanMake none p _ =>
    (inferMiniExprTy st curNs usings mEnv p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr e => some (QualType.plain (.span e))
      | _ => none
  | .stdCall "bssl_make_unique" [t] _ => some (QualType.plain (.uniquePtr t))
  | .stdCall "bssl_make_span" [t] _ => some (QualType.plain (.span t))
  | .stdCall "bssl_make_const_span" [t] _ =>
    some (QualType.plain (.span { t with isConst := true }))
  | .stdCall "bssl_make_span" [] (p :: _) =>
    (inferMiniExprTy st curNs usings mEnv p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr e | .array e _ => some (QualType.plain (.span e))
      | _ => none
  | .stdCall "bssl_make_const_span" [] (p :: _) =>
    (inferMiniExprTy st curNs usings mEnv p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr e | .array e _ => some (QualType.plain (.span { e with isConst := true }))
      | _ => none
  | .call fnPath isG _ =>
    if let some clsCanon := lookupInNsTable st.nsClasses curNs usings fnPath isG then
      let cNs := st.concreteClassNs.getD clsCanon []
      let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
      let (fp, fg) := instFullPath cNs rawNm
      some (QualType.plain (.structTag fp fg))
    else
      let fnCanon? :=
        if fnPath.length == 1 && st.concreteFns.contains fnPath.head! then some fnPath.head!
        else if st.concreteFns.contains (manglePath fnPath) then some (manglePath fnPath)
        else lookupInNsTable st.nsFns curNs usings fnPath isG
      fnCanon?.bind fun fc => (st.concreteFns.get? fc).bind fun fds => fds.head?.map (·.retTy)
  | .methodCall obj m _ =>
    (inferMiniExprTy st curNs usings mEnv obj).bind fun ot =>
      match ot.stripRef.ty with
      | .span e =>
        if m == "data" then some (QualType.plain (.ptr e))
        else if m == "size" then some (QualType.plain CppType.u64)
        else if m == "empty" then some (QualType.plain .bool)
        else if m == "subspan" then some (QualType.plain (.span e))
        else none
      | .optional e =>
        if m == "value" || m == "value_or" then some e
        else if m == "has_value" then some (QualType.plain .bool)
        else none
      | .expected o er =>
        if m == "value" then some o
        else if m == "error" then some er
        else if m == "has_value" then some (QualType.plain .bool)
        else none
      | .uniquePtr e =>
        if m == "get" || m == "release" then some (QualType.plain (.ptr e)) else none
      | .boringArray e | .inplaceVector e _ =>
        if m == "data" then some (QualType.plain (.ptr e))
        else if m == "size" then some (QualType.plain CppType.u64)
        else if m == "empty" then some (QualType.plain .bool)
        else none
      | _ =>
        (resolveClassNameCanon? st curNs usings ot).bind fun clsCanon =>
          (lookupClassDeclAny? st clsCanon).bind fun cd =>
            (cd.methods.find? (·.name == m)).map (·.retTy)
  | .arrowMethodCall ptr m _ =>
    (inferMiniExprTy st curNs usings mEnv ptr).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inner | .uniquePtr inner =>
        (resolveClassNameCanon? st curNs usings inner).bind fun clsCanon =>
          (lookupClassDeclAny? st clsCanon).bind fun cd =>
            (cd.methods.find? (·.name == m)).map (·.retTy)
      | _ => none
  | .callExpr callee _ =>
    (inferMiniExprTy st curNs usings mEnv callee).bind fun ct =>
      (resolveClassNameCanon? st curNs usings ct).bind fun clsCanon =>
        (lookupClassDeclAny? st clsCanon).bind fun cd =>
          ((cd.methods.find? (·.name == "__op_call")).map (·.retTy)).orElse fun () =>
            (cd.operators.find? (·.op == .call)).map (·.retTy)
  | _ => none

private def applyAutoQual (autoPat : QualType) (inferred : QualType) : QualType :=
  match autoPat.ty with
  | .ref inner =>
    let base := { inferred.stripRef with isConst := inner.isConst || inferred.stripRef.isConst }
    QualType.plain (.ref base)
  | .ptr inner =>
    match inferred.stripRef.ty with
    | .ptr elem =>
      QualType.plain (.ptr { elem with isConst := inner.isConst || elem.isConst })
    | _ => inferred.stripRef
  | _ => { inferred.stripRef with isConst := autoPat.isConst }

mutual
  /-- Evaluate a compile-time constant expression in Pass 0.6, first resolving any nested
  template applications in `sizeof`/`alignof`/`offsetof` and `Template<...>::CONST`. -/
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

  /-- Normalize raw template arguments against `tparams`, evaluating defaults sequentially. -/
  private partial def normalizeTemplateArgs (label : String) (tmplNs : List String)
      (tmplUsings : ScopeUsings) (callNs : List String) (callUsings : ScopeUsings)
      (tparams : List TemplateParam) (rawArgs : List TemplateArg) :
      MonoM (List CanonTemplateArg) := do
    if rawArgs.length > tparams.length then
      throw s!"too many template arguments for '{label}' ({rawArgs.length} > {tparams.length})"
    let mut canonArgs : List CanonTemplateArg := []
    let mut env : SubstEnv := {}
    for i in [:tparams.length] do
      let tp := tparams[i]!
      match rawArgs[i]? with
      | some rawArg =>
        match tp, rawArg with
        | .typeParam nm _, .typeArg ty =>
          let nty ← normalizeQualType callNs callUsings ty true
          canonArgs := canonArgs ++ [.typeArg nty]
          env := { env with typeMap := env.typeMap.insert nm nty }
        | .nonTypeParam ptyRaw nm _, .exprArg e =>
          let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
          let pty ← normalizeQualType tmplNs tmplUsings ptySub true
          let st ← get
          if !isValidNttpType st.constEnv pty then
            throw s!"non-type template parameter '{nm}' must have integral, bool, or enum type"
          let rawV ← evalMonoConstInt callNs callUsings {} e
          let st2 ← get
          let normV := normalizeConstForTy st2.constEnv pty rawV
          canonArgs := canonArgs ++ [.valArg pty normV]
          env := { env with valMap := env.valMap.insert nm (pty, normV) }
        | .typeParam nm _, .exprArg _ =>
          throw s!"template parameter '{nm}' of '{label}' expects a type, got an expression"
        | .nonTypeParam _ nm _, .typeArg _ =>
          throw s!"non-type template parameter '{nm}' of '{label}' expects a value, got a type"
      | none =>
        match tp with
        | .typeParam nm (some defTyRaw) =>
          let defSub ← MonadExcept.ofExcept (substQualType env defTyRaw)
          let defNorm ← normalizeQualType tmplNs tmplUsings defSub true
          canonArgs := canonArgs ++ [.typeArg defNorm]
          env := { env with typeMap := env.typeMap.insert nm defNorm }
        | .nonTypeParam ptyRaw nm (some defERaw) =>
          let ptySub ← MonadExcept.ofExcept (substQualType env ptyRaw)
          let pty ← normalizeQualType tmplNs tmplUsings ptySub true
          let st ← get
          if !isValidNttpType st.constEnv pty then
            throw s!"non-type template parameter '{nm}' must have integral, bool, or enum type"
          let defESub ← MonadExcept.ofExcept (substExpr env defERaw)
          let rawV ← evalMonoConstInt tmplNs tmplUsings {} defESub
          let st2 ← get
          let normV := normalizeConstForTy st2.constEnv pty rawV
          canonArgs := canonArgs ++ [.valArg pty normV]
          env := { env with valMap := env.valMap.insert nm (pty, normV) }
        | .typeParam nm none | .nonTypeParam _ nm none =>
          throw s!"too few template arguments for '{label}' (missing '{nm}')"
    pure canonArgs

  /-- Normalize a `QualType`: erases all `.templateApp`, `.arrayExpr`, `.inplaceVectorExpr`,
  and when `expandAliases := true` resolves `using`/`typedef` aliases to canonical form for
  template-argument equivalence (`using Word = u32; Buf<Word, 8> === Buf<u32, 8>`). -/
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

  /-- Instantiate a class template `td` at canonical `canonArgs`, emitting its monomorphized
  `ClassDecl` (plus any out-of-line member definitions) in topological order. -/
  private partial def instantiateClassTemplate (td : ClassTemplateDef)
      (canonArgs : List CanonTemplateArg) : MonoM (List String × String × Bool) := do
    if td.cd.isForwardDecl then
      throw s!"cannot instantiate incomplete forward-declared class template '{td.canonPath}'"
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
    let (fp, fg) := instFullPath td.defNs localName
    let env := buildSubstEnvFromArgs td.params canonArgs (some (td.rawName, fp, td.cd.isUnion))
    let cdSub ← MonadExcept.ofExcept (substClassDecl env localName td.cd)
    -- Resolve base class template args if any
    let (baseCls', baseTArgs') ← match cdSub.baseClass, cdSub.baseTemplateArgs with
      | some (bIsG, bPath), some bTArgs =>
        let (bp, bg) ← resolveTemplateClassApp td.defNs td.defUsings bPath bIsG bTArgs
        pure (some (bg, bp), none)
      | bc, _ => pure (bc, none)
    -- Normalize class typeAliases and static constexprs first
    let mut clsUsings := td.defUsings
    let mut normAliases : List (String × QualType) := []
    for (anm, aty) in cdSub.typeAliases do
      let nty ← normalizeQualType td.defNs clsUsings aty false
      normAliases := normAliases ++ [(anm, nty)]
      clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert anm nty }
    let mut clsConstLocs : Std.HashMap String Int := {}
    let mut normConsts : List ConstexprDecl := []
    for c in cdSub.consts do
      let cty ← normalizeQualType td.defNs clsUsings c.ty false
      let cInit ← prepareConstExpr td.defNs clsUsings c.init
      let v ← evalMonoConstInt td.defNs clsUsings clsConstLocs cInit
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
      let vc ← evalMonoConstInt td.defNs clsUsings clsConstLocs saCond
      if vc == 0 then
        throw s!"static assertion failed in '{ppInstantiation td.canonPath canonArgs}': \"{saMsg}\""
    -- Normalize fields (resolving deferred arrayExpr/inplaceVectorExpr/bitWidthExpr)
    let normFields ← cdSub.fields.mapM fun f => do
      let fty ← normalizeQualType td.defNs clsUsings f.ty false
      let bw'? ← match f.bitWidth, f.bitWidthExpr with
        | some w, _ => pure (some w)
        | none, some we =>
          let v ← evalMonoConstInt td.defNs clsUsings clsConstLocs we
          if v < 0 then throw s!"negative bitfield width ({v}) in '{canonName}'"
          pure (some v.toNat)
        | none, none => pure none
      pure { f with ty := fty, bitWidth := bw'?, bitWidthExpr := none }
    -- Register preliminary concrete ClassDecl + layout so self-methods & sizeof(Self) work!
    let prelimCd : ClassDecl := {
      cdSub with
      baseClass := baseCls', baseTemplateArgs := baseTArgs'
      fields := normFields, typeAliases := normAliases, consts := normConsts
      staticAsserts := [], templateMethods := []
    }
    modify fun s => {
      s with
      emittedClassDecls := s.emittedClassDecls.insert canonName prelimCd
      constEnv := s.constEnv.registerClassLayout canonName prelimCd
    }
    -- Register member function templates for on-demand instantiation
    if !cdSub.templateMethods.isEmpty then
      let ents := cdSub.templateMethods.map fun (mtps, md) => {
        clsCanon := canonName, clsDefNs := td.defNs, clsDefUsings := clsUsings
        clsLocalName := localName, tparams := mtps, md : MemberTmplEntry
      }
      modify fun s => { s with classTmplMethods := s.classTmplMethods.insert canonName ents }
    -- Build base MiniTypeEnv for class members (`this` + fields)
    let mkClsMiniEnv (isConstThis : Bool) (params : List ParamDecl) : MiniTypeEnv := Id.run do
      let mut locs : Std.HashMap String QualType := {}
      let thisInner : QualType := {
        ty := if td.cd.isUnion then .unionTag fp fg else .structTag fp fg
        isConst := isConstThis
      }
      locs := locs.insert "this" (QualType.plain (.ptr thisInner))
      for f in normFields do
        if let some fnm := f.name then
          locs := locs.insert fnm { f.ty with isConst := isConstThis || f.ty.isConst }
      for p in params do
        if let some pnm := p.name then locs := locs.insert pnm p.ty
      return { locals := locs, enclosingClass? := some canonName }
    let normFieldDefaults ← cdSub.fieldDefaults.mapM fun (nm, e) => do
      pure (nm, ← monoExpr td.defNs clsUsings (mkClsMiniEnv false []) e)
    let normNested ← cdSub.nestedDecls.mapM fun nd =>
      monoNestedDecl td.defNs clsUsings nd
    let normMethods ← cdSub.methods.mapM fun m =>
      monoMethodDecl td.defNs clsUsings clsConstLocs (mkClsMiniEnv m.isConst) m
    let normCtors ← cdSub.ctors.mapM fun c =>
      monoCtorDecl td.defNs clsUsings clsConstLocs (mkClsMiniEnv false) c
    let normDtor? ← cdSub.dtor.mapM fun dt =>
      monoDtorDecl td.defNs clsUsings clsConstLocs (mkClsMiniEnv false []) dt
    let normAssigns ← cdSub.assignOps.mapM fun a =>
      monoAssignOpDecl td.defNs clsUsings clsConstLocs (mkClsMiniEnv false) a
    let normOps ← cdSub.operators.mapM fun o =>
      monoOperatorDecl td.defNs clsUsings clsConstLocs (mkClsMiniEnv o.isConst) o
    -- Instantiate attached out-of-line definitions
    let mut oolDecls : List (List String × CppDecl) := []
    for om in td.oolMethods do
      let oEnv := buildSubstEnvFromArgs om.params canonArgs (some (td.rawName, fp, td.cd.isUnion))
      let fdSub ← MonadExcept.ofExcept (substFnDecl oEnv om.fd)
      let retTy' ← normalizeQualType om.defNs om.defUsings fdSub.retTy false
      let ps' ← fdSub.params.mapM fun p => do
        let pty' ← normalizeQualType om.defNs om.defUsings p.ty false
        let def'? ← p.defaultVal.mapM (monoExpr om.defNs om.defUsings {})
        pure { p with ty := pty', defaultVal := def'? }
      let body'? ← fdSub.body.mapM fun ss => do
        let (ssP, _) ← pruneIfConstexprStmtList om.defNs clsUsings clsConstLocs ss
        let (ssM, _) ← monoStmtList om.defNs clsUsings (mkClsMiniEnv fdSub.isConstMethod ps') ssP
        pure ssM
      let fdFinal : FnDecl := {
        fdSub with qualClass := some [localName], retTy := retTy', params := ps', body := body'?
      }
      oolDecls := oolDecls ++ [(td.defNs, .fnDecl fdFinal)]
    for oc in td.oolCtors do
      let oEnv := buildSubstEnvFromArgs oc.params canonArgs (some (td.rawName, fp, td.cd.isUnion))
      let cSub ← MonadExcept.ofExcept (substCtorDecl oEnv localName oc.ctor)
      let cFinal ← monoCtorDecl oc.defNs clsUsings clsConstLocs (mkClsMiniEnv false) cSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineCtor [localName] cFinal)]
    for odt in td.oolDtors do
      let oEnv := buildSubstEnvFromArgs odt.params canonArgs (some (td.rawName, fp, td.cd.isUnion))
      let dSub ← MonadExcept.ofExcept (substDtorDecl oEnv localName odt.dtor)
      let dFinal ← monoDtorDecl odt.defNs clsUsings clsConstLocs (mkClsMiniEnv false []) dSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineDtor [localName] dFinal)]
    for oa in td.oolAssigns do
      let oEnv := buildSubstEnvFromArgs oa.params canonArgs (some (td.rawName, fp, td.cd.isUnion))
      let aSub ← MonadExcept.ofExcept (substAssignOpDecl oEnv localName oa.aop)
      let aFinal ← monoAssignOpDecl oa.defNs clsUsings clsConstLocs (mkClsMiniEnv false) aSub
      oolDecls := oolDecls ++ [(td.defNs, .outOfLineAssignOp [localName] aFinal)]
    for oop in td.oolOps do
      let oEnv := buildSubstEnvFromArgs oop.params canonArgs (some (td.rawName, fp, td.cd.isUnion))
      let opSub ← MonadExcept.ofExcept (substOperatorDecl oEnv oop.od)
      let opFinal ←
        monoOperatorDecl oop.defNs clsUsings clsConstLocs (mkClsMiniEnv opSub.isConst) opSub
      let opDecl := CppDecl.operatorDecl { opFinal with qualClass := some [localName] }
      oolDecls := oolDecls ++ [(td.defNs, opDecl)]
    let stEnd ← get
    let extraMs := stEnd.extraClassMethods.getD canonName []
    let finalCd : ClassDecl := {
      prelimCd with
      fieldDefaults := normFieldDefaults
      nestedDecls := normNested
      methods := normMethods ++ extraMs
      ctors := normCtors
      dtor := normDtor?
      assignOps := normAssigns
      operators := normOps
    }
    let res := (td.defNs, localName, td.cd.isUnion)
    let fwdDecl? : List (List String × CppDecl) :=
      if stEnd.needsFwdDecl.contains canonName then
        [(td.defNs, .classDecl {
          name := localName, isClass := td.cd.isClass, isUnion := td.cd.isUnion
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

  /-- Instantiate a function template `ftd` at canonical `canonArgs`, emitting its monomorphized
  `FnDecl` (with immediate `if constexpr` pruning before scanning body for nested calls). -/
  private partial def instantiateFnTemplate (ftd : FnTemplateDef)
      (canonArgs : List CanonTemplateArg) : MonoM (List String × String) := do
    let localName := mangleTemplateInst ftd.rawName canonArgs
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
    let reg' ← MonadExcept.ofExcept
      (st0.mangleReg.checkAndRecord canonName ftd.canonPath canonArgs false)
    modify fun s => {
      s with
      mangleReg := reg'
      inProgress := s.inProgress.insert canonName
      instStack := ppInstantiation ftd.canonPath canonArgs :: s.instStack
      totalInsts := s.totalInsts + 1
    }
    let env := buildSubstEnvFromArgs ftd.params canonArgs
    let fdSub ← MonadExcept.ofExcept (substFnDecl env ftd.fd)
    let retTy' ← normalizeQualType ftd.defNs ftd.defUsings fdSub.retTy false
    let params' ← fdSub.params.mapM fun p => do
      let pty' ← normalizeQualType ftd.defNs ftd.defUsings p.ty false
      let def'? ← p.defaultVal.mapM (monoExpr ftd.defNs ftd.defUsings {})
      pure { p with ty := pty', defaultVal := def'? }
    let sigFd : FnDecl := {
      fdSub with
      name := localName, isInline := true, isStatic := !fdSub.isExternC
      retTy := retTy', params := params'
    }
    -- Pre-register concrete signature for recursive MiniTypeEnv lookups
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
      let (ssP, _) ← pruneIfConstexprStmtList ftd.defNs ftd.defUsings {} ss
      let (ssM, _) ← monoStmtList ftd.defNs ftd.defUsings initMini ssP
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
    let methInstName := mangleTemplateInst ent.md.name canonArgs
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
    let (fp, fg) := instFullPath ent.clsDefNs ent.clsLocalName
    let isUnion := cd?.map (·.isUnion) |>.getD false
    let mkMini (ps : List ParamDecl) : MiniTypeEnv := Id.run do
      let mut locs : Std.HashMap String QualType := {}
      let thisInner : QualType := {
        ty := if isUnion then .unionTag fp fg else .structTag fp fg
        isConst := mdNamed.isConst
      }
      locs := locs.insert "this" (QualType.plain (.ptr thisInner))
      if let some cd := cd? then
        for f in cd.fields do
          if let some fnm := f.name then
            locs := locs.insert fnm { f.ty with isConst := mdNamed.isConst || f.ty.isConst }
      for p in ps do
        if let some pnm := p.name then locs := locs.insert pnm p.ty
      return { locals := locs, enclosingClass? := some ent.clsCanon }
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

  /-- Complete `DeduceBindings` into full `List CanonTemplateArg` by evaluating any remaining
  unbound parameters from their defaults sequentially (failing closed if any remain unbound). -/
  private partial def finalizeDeducedArgs (label : String) (tmplNs : List String)
      (tmplUsings : ScopeUsings) (tparams : List TemplateParam) (binds : DeduceBindings) :
      MonoM (List CanonTemplateArg) := do
    let mut env : SubstEnv := { typeMap := binds.typeBinds, valMap := binds.valBinds }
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
    pure out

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
      if rawExplicitArgs.length > ftd.params.length then
        lastErr := s!"too many template arguments for '{ftd.canonPath}'"
        continue
      -- Normalize explicit prefix args
      let prefRes : Except String (List CanonTemplateArg) ← try
        let prefParams := ftd.params.take rawExplicitArgs.length
        let pref ← normalizeTemplateArgs ftd.canonPath ftd.defNs ftd.defUsings
          curNs usings prefParams rawExplicitArgs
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
          fA.fd == fB.fd ||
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
    | .templateQualVar path isG targs tail =>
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
          let ents := (st.classTmplMethods.getD clsCanon []).filter (·.md.name == meth)
          if !ents.isEmpty then
            let hasConcrete := ((lookupClassDeclAny? st clsCanon).map (·.methods) |>.getD []).any
              (·.name == meth)
            if !hasConcrete then
              let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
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
            let ents := (st.classTmplMethods.getD clsCanon []).filter (·.md.name == meth)
            if !ents.isEmpty then
              let hasConcrete := ((lookupClassDeclAny? st clsCanon).map (·.methods) |>.getD []).any
                (·.name == meth)
              if !hasConcrete then
                let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
                let mInst ← selectAndInstantiateMemberTemplate curNs usings ents [] argTys
                return .arrowMethodCall ptr' mInst args'
      pure (.arrowMethodCall ptr' meth args')
    | .call fnPath isG args =>
      let args' ← args.mapM (monoExpr curNs usings mEnv)
      let st ← get
      -- If a local variable shadows this name (e.g., functor `f(x)`), do NOT deduce as fn template!
      if !isG && fnPath.length == 1 && mEnv.locals.contains fnPath.head! then
        return .call fnPath false args'
      -- Check if an enclosing class has a member template with this name
      if !isG && fnPath.length == 1 then
        if let some clsCanon := mEnv.enclosingClass? then
          let methNm := fnPath.head!
          let ents := (st.classTmplMethods.getD clsCanon []).filter (·.md.name == methNm)
          if !ents.isEmpty then
            let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
            let mInst ← selectAndInstantiateMemberTemplate curNs usings ents [] argTys
            return .call [mInst] false args'
      -- Check deduced free function template call (preferring non-template exact arity if present)
      if let some fnCanon := lookupInNsTable st.nsFnTmpls curNs usings fnPath isG then
        let hasExactConcrete := match lookupInNsTable st.nsFns curNs usings fnPath isG with
          | some cCanon =>
            (st.concreteFns.getD cCanon []).any fun fd =>
              args'.length <= fd.params.length &&
              (fd.params.drop args'.length).all (·.defaultVal.isSome)
          | none => false
        if !hasExactConcrete then
          let cands := st.fnTmpls.getD fnCanon []
          let argTys := args'.map (inferMiniExprTy st curNs usings mEnv)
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
      if rawExplicitArgs.length > ent.tparams.length then
        lastErr := s!"too many template arguments for member '{ent.md.name}'"
        continue
      let prefRes : Except String (List CanonTemplateArg) ← try
        let pref ← normalizeTemplateArgs ent.md.name ent.clsDefNs ent.clsDefUsings
          curNs usings (ent.tparams.take rawExplicitArgs.length) rawExplicitArgs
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
      let varTy :=
        if ty'.hasAuto then
          match inferMiniExprTy st curNs usings mEnv r' with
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
    | .templateOutOfLineDtor _ _ _ _ | .templateOutOfLineAssignOp _ _ _ _
    | .templateExplicitInst _ _ _ _ =>
      -- All template declarations are erased once monomorphized on demand
      pure ()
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
        let (fp, fg) := instFullPath curNs cd.name
        let mkMini (isC : Bool) (ps : List ParamDecl) : MiniTypeEnv := Id.run do
          let mut locs : Std.HashMap String QualType := {}
          let thisInner : QualType := {
            ty := if cd.isUnion then .unionTag fp fg else .structTag fp fg, isConst := isC
          }
          locs := locs.insert "this" (QualType.plain (.ptr thisInner))
          for f in flds' do
            if let some fnm := f.name then
              locs := locs.insert fnm { f.ty with isConst := isC || f.ty.isConst }
          for p in ps do
            if let some pnm := p.name then locs := locs.insert pnm p.ty
          return { locals := locs, enclosingClass? := some canon }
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
          baseClass := baseCls', baseTemplateArgs := baseTArgs'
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

/-- Patch any concrete or instantiated `ClassDecl`s that received lazily instantiated member
function templates after their initial emission. -/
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
          let missing := ms.filter fun m => !cd.methods.any (·.name == m.name)
          if missing.isEmpty then d
          else .classDecl { cd with methods := cd.methods ++ missing }
    | other => other

/-- Pass 0.6 entry point: monomorphize all user-defined class, function, member, and alias
templates, resolve all deferred array/`InplaceVector`/bitfield dimensions, and erase all
template AST nodes into concrete Tier-1 C++0 declarations. -/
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
