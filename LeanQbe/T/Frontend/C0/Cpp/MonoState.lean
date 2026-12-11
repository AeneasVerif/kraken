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
import LeanQbe.T.Frontend.C0.Cpp.AstMap

/-!
# Pass 0.6 Monomorphizer State, Specialization Tables & MiniTypeEnv (`MonoState`)

Pure (non-`meta`) data structures, scope lookup utilities, template-parameter validators,
fast-path template detection, `SubstEnv` builders (including variadic packs), and
lightweight `MiniTypeEnv` type inference shared by `MonoTemplates`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

def maxInstDepth : Nat := 64
def maxTotalInsts : Nat := 4096
def maxAliasDepth : Nat := 32

structure OutOfLineTmplMethod where
  params : List TemplateParam
  clsArgs : List TemplateArg := []
  fd : FnDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

structure OutOfLineTmplCtor where
  params : List TemplateParam
  clsArgs : List TemplateArg := []
  ctor : CtorDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

structure OutOfLineTmplDtor where
  params : List TemplateParam
  clsArgs : List TemplateArg := []
  dtor : DtorDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

structure OutOfLineTmplAssign where
  params : List TemplateParam
  clsArgs : List TemplateArg := []
  aop : AssignOpDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

structure OutOfLineTmplOp where
  params : List TemplateParam
  clsArgs : List TemplateArg := []
  od : OperatorDecl
  defNs : List String
  defUsings : ScopeUsings
  deriving Inhabited

/-- Explicit (`params = []`) or partial (`params ≠ []`) class template specialization. -/
structure ClassSpecDef where
  params : List TemplateParam
  specArgs : List TemplateArg
  defNs : List String
  defUsings : ScopeUsings
  cd : ClassDecl
  oolMethods : List OutOfLineTmplMethod := []
  oolCtors : List OutOfLineTmplCtor := []
  oolDtors : List OutOfLineTmplDtor := []
  oolAssigns : List OutOfLineTmplAssign := []
  oolOps : List OutOfLineTmplOp := []
  deriving Inhabited

structure ClassTemplateDef where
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
  explicitSpecs : List ClassSpecDef := []
  partialSpecs : List ClassSpecDef := []
  deriving Inhabited

structure AliasTemplateDef where
  canonPath : String
  rawName : String
  defNs : List String
  defUsings : ScopeUsings
  params : List TemplateParam
  target : QualType
  deriving Inhabited

structure FnTemplateDef where
  canonPath : String
  rawName : String
  defNs : List String
  defUsings : ScopeUsings
  params : List TemplateParam
  fd : FnDecl
  ovIdx : Nat := 0
  deriving Inhabited

/-- Explicit function template specialization (`template<> Ret fn<Args...>(...)`). -/
structure FnSpecDef where
  canonPath : String
  rawName : String
  defNs : List String
  defUsings : ScopeUsings
  specArgs? : Option (List TemplateArg)
  fd : FnDecl
  deriving Inhabited

structure MemberTmplEntry where
  clsCanon : String
  clsDefNs : List String
  clsDefUsings : ScopeUsings
  clsLocalName : String
  tparams : List TemplateParam
  md : MethodDecl
  ovIdx : Nat := 0
  clsConstLocs : Std.HashMap String (QualType × Int) := {}
  deriving Inhabited

/-- Deferred regular class-template method instantiated lazily on first call (or on
`template struct Foo<...>;`). -/
structure LazyMethodEntry where
  clsCanon : String
  clsDefNs : List String
  clsDefUsings : ScopeUsings
  clsLocalName : String
  clsIsUnion : Bool
  clsConstLocs : Std.HashMap String (QualType × Int)
  clsFields : List CppFieldDecl
  md : MethodDecl
  deriving Inhabited

structure MiniTypeEnv where
  locals : Std.HashMap String QualType := {}
  enclosingClass? : Option String := none
  memBacked : Std.HashSet String := {}
  deriving Inhabited

structure MonoState where
  classTmpls : Std.HashMap String ClassTemplateDef := {}
  aliasTmpls : Std.HashMap String AliasTemplateDef := {}
  fnTmpls : Std.HashMap String (List FnTemplateDef) := {}
  fnSpecs : Std.HashMap String (List FnSpecDef) := {}
  nsClassTmpls : Std.HashMap String (Std.HashMap String String) := {}
  nsAliasTmpls : Std.HashMap String (Std.HashMap String String) := {}
  nsFnTmpls : Std.HashMap String (Std.HashMap String String) := {}
  nsUsings : Std.HashMap String ScopeUsings := {}
  nsClasses : Std.HashMap String (Std.HashMap String String) := {}
  nsEnums : Std.HashMap String (Std.HashMap String String) := {}
  nsAliases : Std.HashMap String (Std.HashMap String (List String × QualType)) := {}
  nsFns : Std.HashMap String (Std.HashMap String String) := {}
  nsConstVars : Std.HashMap String (Std.HashMap String QualType) := {}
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
  nextLambdaId : Nat := 0
  classTmplMethods : Std.HashMap String (List MemberTmplEntry) := {}
  instMemberMethods : Std.HashMap String (Std.HashSet String) := {}
  lazyClassMethods : Std.HashMap String (List LazyMethodEntry) := {}
  instLazyMethods : Std.HashMap String (Std.HashSet String) := {}
  extraClassMethods : Std.HashMap String (List MethodDecl) := {}
  pendingClasses : List (List String × CppDecl) := []
  pendingFns : List (List String × CppDecl) := []
  emittedClassDecls : Std.HashMap String ClassDecl := {}
  deriving Inhabited

abbrev MonoM := StateT MonoState (Except String)

/-! ## Scope & Namespace Lookup Helpers -/

def insertNsMap {α : Type} (m : Std.HashMap String (Std.HashMap String α))
    (nsKey k : String) (v : α) : Std.HashMap String (Std.HashMap String α) :=
  let sub := m.getD nsKey {}
  m.insert nsKey (sub.insert k v)

def activeUsingsAt (st : MonoState) (curNs : List String) : ScopeUsings :=
  (enclosingNsPrefixes curNs).reverse.foldl (fun acc p =>
    match st.nsUsings.get? (manglePath p) with
    | some u => acc.merge u
    | none => acc) {}

def lookupInNsTable {α : Type} (tbl : Std.HashMap String (Std.HashMap String α))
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

def wrapInNs (ns : List String) (d : CppDecl) : CppDecl :=
  if ns.isEmpty then d else .namespaceDecl ns [d]

def instFullPath (defNs : List String) (localName : String) : List String × Bool :=
  if defNs.isEmpty then ([localName], false) else (defNs ++ [localName], true)

/-- Validate template parameter list: no duplicate names, at most one parameter pack,
trailing pack requirement for class/alias templates, and trailing-default rule. -/
def validateTemplateParams (label : String) (params : List TemplateParam)
    (requireTrailingDefaults : Bool) (allowDefaults : Bool := true)
    (requireTrailingPack : Bool := true) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  let mut sawDef := false
  let mut sawPack := false
  for tp in params do
    let (nm, hasDef, isPack) := match tp with
      | .typeParam n d? => (n, d?.isSome, false)
      | .nonTypeParam _ n d? => (n, d?.isSome, false)
      | .typePackParam n => (n, false, true)
      | .nonTypePackParam _ n => (n, false, true)
    if seen.contains nm then
      throw s!"duplicate template parameter '{nm}' in '{label}'"
    seen := seen.insert nm
    if sawPack then
      if isPack then
        throw s!"at most one template parameter pack is supported in '{label}'"
      if requireTrailingPack then
        throw s!"template parameter pack must be the last parameter in '{label}'"
    if isPack then
      sawPack := true
    if hasDef then
      if !allowDefaults then
        throw s!"default template arguments are not allowed in partial specialization '{label}'"
      sawDef := true
    else if sawDef && requireTrailingDefaults && !isPack then
      throw s!"non-trailing default template argument before parameter '{nm}' in '{label}'"

/-! ## Fast-Path Detection -/

mutual
  partial def typeNeedsMono : CppType → Bool
    | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ => true
    | .ptr e | .ref e | .rvalRef e | .array e _ | .optional e | .span e
    | .uniquePtr e | .boringArray e | .inplaceVector e _ => typeNeedsMono e.ty
    | .expected o er => typeNeedsMono o.ty || typeNeedsMono er.ty
    | .tuple ts => ts.any fun t => typeNeedsMono t.ty
    | .fnPtr ret ps => typeNeedsMono ret.ty || ps.any fun p => typeNeedsMono p.ty
    | .anonAggregate _ flds =>
      flds.any fun f => typeNeedsMono f.ty.ty || f.bitWidthExpr.isSome
    | _ => false

  partial def exprNeedsMono : CppExpr → Bool
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ => true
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
    | .lambda _ caps ps rt? _ body =>
      caps.any (fun | .initVal _ ie | .initRef _ ie => exprNeedsMono ie | _ => false) ||
      ps.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
      (rt?.any fun r => typeNeedsMono r.ty) ||
      body.any stmtNeedsMono
    | _ => false

  partial def lvalNeedsMono : CppLVal → Bool
    | .var _ => false
    | .deref p | .arrow p _ | .exprDot p _ => exprNeedsMono p
    | .index a i => exprNeedsMono a || exprNeedsMono i
    | .dot b _ => lvalNeedsMono b

  partial def stmtNeedsMono : CppStmt → Bool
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

  partial def declNeedsMono : CppDecl → Bool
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
      c.params.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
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
      cd.ctors.any (fun c =>
        c.params.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
        c.inits.any (fun mi => mi.args.any exprNeedsMono) ||
        (c.body.any fun ss => ss.any stmtNeedsMono)) ||
      (cd.dtor.any fun dt => dt.body.any fun ss => ss.any stmtNeedsMono) ||
      cd.assignOps.any (fun a => typeNeedsMono a.retTy.ty || typeNeedsMono a.param.ty.ty ||
        (a.body.any fun ss => ss.any stmtNeedsMono)) ||
      cd.operators.any (fun o => typeNeedsMono o.retTy.ty ||
        o.params.any (fun p => typeNeedsMono p.ty.ty || p.defaultVal.any exprNeedsMono) ||
        (o.body.any fun ss => ss.any stmtNeedsMono))
    | _ => false
end

/-! ## `SubstEnv` Builders & Lightweight `MiniTypeEnv` Inference -/

/-- Build a `SubstEnv` from template parameters and flattened canonical arguments
(supporting a trailing type or NTTP parameter pack). -/
def buildSubstEnvFromArgs (params : List TemplateParam) (args : List CanonTemplateArg)
    (selfClass? : Option (String × List String × Bool) := none) : SubstEnv := Id.run do
  let mut tmap : Std.HashMap String QualType := {}
  let mut vmap : Std.HashMap String (QualType × Int) := {}
  let mut tpmap : Std.HashMap String (List QualType) := {}
  let mut vpmap : Std.HashMap String (QualType × List Int) := {}
  let mut rem := args
  for tp in params do
    match tp with
    | .typeParam nm _ =>
      if let .typeArg ty :: rest := rem then
        tmap := tmap.insert nm ty
        rem := rest
    | .nonTypeParam _ nm _ =>
      if let .valArg ty v :: rest := rem then
        vmap := vmap.insert nm (ty, v)
        rem := rest
    | .typePackParam nm =>
      let mut ts : List QualType := []
      for a in rem do
        if let .typeArg ty := a then ts := ts ++ [ty]
      tpmap := tpmap.insert nm ts
      rem := []
    | .nonTypePackParam pty nm =>
      let mut vs : List Int := []
      let mut elemTy := pty
      for a in rem do
        if let .valArg ty v := a then
          elemTy := ty
          vs := vs ++ [v]
      vpmap := vpmap.insert nm (elemTy, vs)
      rem := []
  return {
    typeMap := tmap, valMap := vmap, typePackMap := tpmap, valPackMap := vpmap, selfClass?
  }

/-- Build a `SubstEnv` directly from `DeduceBindings` (used for class partial specializations). -/
def buildSubstEnvFromBinds (binds : DeduceBindings)
    (selfClass? : Option (String × List String × Bool) := none) : SubstEnv :=
  {
    typeMap := binds.typeBinds
    valMap := binds.valBinds
    typePackMap := binds.typePackBinds
    valPackMap := binds.valPackBinds
    selfClass?
  }

def lookupClassDeclAny? (st : MonoState) (clsCanon : String) : Option ClassDecl :=
  (st.emittedClassDecls.get? clsCanon).orElse fun () => st.concreteClasses.get? clsCanon

partial def resolveClassNameCanon? (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qt : QualType) (enclosingClass? : Option String := none) (fuel : Nat := 16) :
    Option String :=
  if fuel == 0 then none
  else
    let checkNested (encCanon subNm : String) : Option String :=
      let encNs := st.concreteClassNs.getD encCanon []
      let cd? := lookupClassDeclAny? st encCanon
      let encRaw := cd?.map (·.name) |>.getD encCanon
      let cand := manglePath (encNs ++ [encRaw, subNm])
      if st.concreteClasses.contains cand || st.emittedClassDecls.contains cand then some cand
      else
        cd?.bind fun cd =>
          match cd.typeAliases.find? (·.1 == subNm) with
          | some (_, tgt) =>
            resolveClassNameCanon? st encNs (activeUsingsAt st encNs) tgt (some encCanon) (fuel - 1)
          | none => none
    match qt.stripRef.ty with
    | .structTag p isG | .unionTag p isG | .named p isG =>
      let localHit? : Option String :=
        if !isG && p.length == 1 then
          let nm := p.head!
          let aliasHit := (usings.typeAliases.get? nm).bind fun tgt =>
            resolveClassNameCanon? st curNs usings tgt enclosingClass? (fuel - 1)
          aliasHit.orElse fun () => enclosingClass?.bind fun enc => checkNested enc nm
        else none
      localHit?.orElse fun () =>
        let k := manglePath p
        if st.concreteClasses.contains k || st.emittedClassDecls.contains k then some k
        else if let some c := lookupInNsTable st.nsClasses curNs usings p isG then some c
        else if let some (aNs, tgt) := lookupInNsTable st.nsAliases curNs usings p isG then
          resolveClassNameCanon? st aNs (activeUsingsAt st aNs) tgt enclosingClass? (fuel - 1)
        else if p.length >= 2 then
          let encQt := QualType.plain (.named p.dropLast isG)
          (resolveClassNameCanon? st curNs usings encQt enclosingClass? (fuel - 1)).bind fun encC =>
            checkNested encC p.getLast!
        else none
    | _ => none

def lookupClassBaseCanon? (st : MonoState) (clsCanon : String) : Option String := do
  let cd ← lookupClassDeclAny? st clsCanon
  let (bIsG, bPath) ← cd.baseClass
  let cNs := st.concreteClassNs.getD clsCanon []
  let cU := activeUsingsAt st cNs
  let m := manglePath bPath
  if st.concreteClasses.contains m || st.emittedClassDecls.contains m ||
      st.classTmplMethods.contains m || st.lazyClassMethods.contains m then
    if m == clsCanon then none else some m
  else
    let bc ← lookupInNsTable st.nsClasses cNs cU bPath bIsG
    if bc == clsCanon then none else some bc

partial def lookupClassFieldInHierarchy? (st : MonoState) (clsCanon fld : String)
    (fuel : Nat := 16) : Option QualType :=
  if fuel == 0 then none
  else match lookupClassDeclAny? st clsCanon with
    | some cd =>
      match cd.fields.find? (·.name == some fld) with
      | some f => some f.ty
      | none =>
        (lookupClassBaseCanon? st clsCanon).bind fun bc =>
          lookupClassFieldInHierarchy? st bc fld (fuel - 1)
    | none => none

partial def lookupClassMethodRetTy? (st : MonoState) (clsCanon meth : String)
    (fuel : Nat := 16) : Option QualType :=
  if fuel == 0 then none
  else
    let fromConcrete := (lookupClassDeclAny? st clsCanon).bind fun cd =>
      (cd.methods.find? (·.name == meth)).map (·.retTy)
    let fromLazy := fromConcrete.orElse fun () =>
      ((st.lazyClassMethods.getD clsCanon []).find? (·.md.name == meth)).map (·.md.retTy)
    fromLazy.orElse fun () =>
      (lookupClassBaseCanon? st clsCanon).bind fun bc =>
        lookupClassMethodRetTy? st bc meth (fuel - 1)

partial def lookupClassOperatorRetTy? (st : MonoState) (clsCanon : String)
    (op : OverloadOp) (fuel : Nat := 16) : Option QualType :=
  if fuel == 0 then none
  else
    let fromOp := (lookupClassDeclAny? st clsCanon).bind fun cd =>
      (cd.operators.find? (·.op == op)).map (·.retTy)
    fromOp.orElse fun () =>
      (lookupClassBaseCanon? st clsCanon).bind fun bc =>
        lookupClassOperatorRetTy? st bc op (fuel - 1)

partial def lookupClassTmplMethodsInHierarchy (st : MonoState) (clsCanon meth : String)
    (fuel : Nat := 16) : List MemberTmplEntry :=
  if fuel == 0 then []
  else
    let own := (st.classTmplMethods.getD clsCanon []).filter (·.md.name == meth)
    if !own.isEmpty then own
    else match lookupClassBaseCanon? st clsCanon with
      | some bc => lookupClassTmplMethodsInHierarchy st bc meth (fuel - 1)
      | none => []

private partial def concreteParamMatches (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) (pTy : QualType) (aTy? : Option QualType) : Bool :=
  match aTy? with
  | none => true
  | some aTy =>
    let aVal := aTy.stripRef
    match pTy.ty with
    | .ref pIn =>
      if !pIn.isConst && aVal.isConst then false
      else concreteParamMatches st curNs usings pIn (some aVal)
    | .rvalRef pIn =>
      if !pIn.isConst && aVal.isConst then false
      else concreteParamMatches st curNs usings pIn (some aVal)
    | .ptr pIn =>
      match aVal.ty with
      | .nullptrTy => true
      | .ptr aIn =>
        if !pIn.isConst && aIn.isConst then false
        else if pIn.ty == .void || aIn.ty == .void then true
        else pIn.ty == aIn.ty
      | .array aIn _ =>
        if !pIn.isConst && aIn.isConst then false
        else if pIn.ty == .void then true
        else pIn.ty == aIn.ty
      | _ => false
    | .bool | .int _ _ | .f64 =>
      match aVal.ty with
      | .bool | .int _ _ | .f64 => true
      | _ => false
    | .span pIn =>
      match aVal.ty with
      | .span aIn =>
        if !pIn.isConst && aIn.isConst then false
        else pIn.ty == aIn.ty
      | _ => false
    | _ =>
      match resolveClassNameCanon? st curNs usings pTy,
            resolveClassNameCanon? st curNs usings aVal with
      | some pc, some ac => pc == ac
      | _, _ => pTy.ty == aVal.ty

partial def hasMatchingConcreteMethod (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) (clsCanon meth : String) (recvIsConst : Option Bool)
    (argTys : List (Option QualType)) (fuel : Nat := 16) : Bool :=
  if fuel == 0 then false
  else
    let concreteMs := (lookupClassDeclAny? st clsCanon).map (·.methods) |>.getD []
    let lazyMs := (st.lazyClassMethods.getD clsCanon []).map (·.md)
    let allMs := (concreteMs ++ lazyMs).filter (·.name == meth)
    let hitHere := allMs.any fun m =>
      let constOk := match recvIsConst with
        | some true => m.isConst || m.isStatic
        | _ => true
      constOk &&
      argTys.length <= m.params.length &&
      (m.params.drop argTys.length).all (·.defaultVal.isSome) &&
      ((m.params.take argTys.length).zip argTys).all fun (p, a?) =>
        concreteParamMatches st curNs usings p.ty a?
    if hitHere then true
    else match lookupClassBaseCanon? st clsCanon with
      | some bc =>
        hasMatchingConcreteMethod st curNs usings bc meth recvIsConst argTys (fuel - 1)
      | none => false

private def lookupQualVarMini (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isG : Bool) : Option QualType :=
  if let some qt := lookupInNsTable st.nsConstVars curNs usings path isG then some qt
  else
    let direct? (p : List String) : Option QualType :=
      (st.constEnv.constTys.get? (String.intercalate "::" p)).orElse fun () =>
        st.constEnv.constTys.get? (manglePath p)
    let fromConst :=
      if isG then direct? path
      else (enclosingNsPrefixes curNs).findSome? fun pfx => direct? (pfx ++ path)
    fromConst.orElse fun () =>
      if path.length >= 2 then
        let clsPath := path.dropLast
        let item := path.getLast!
        let clsQt := QualType.plain (.named clsPath isG)
        (resolveClassNameCanon? st curNs usings clsQt).bind fun clsCanon =>
          (lookupClassDeclAny? st clsCanon).bind fun cd =>
            (cd.consts.find? (·.name == item)).map (·.ty)
      else none

partial def inferMiniExprTy (st : MonoState) (curNs : List String) (usings : ScopeUsings)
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
      (lookupInNsTable st.nsConstVars curNs usings [nm] false).orElse fun () =>
        (st.constEnv.constTys.get? nm).orElse fun () =>
          mEnv.enclosingClass?.bind fun clsCanon =>
            (lookupClassFieldInHierarchy? st clsCanon nm).orElse fun () =>
              (lookupClassDeclAny? st clsCanon).bind fun cd =>
                (cd.consts.find? (·.name == nm)).map (·.ty)
  | .qualVar path isG => lookupQualVarMini st curNs usings path isG
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => some ty
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ | .sizeofPack _ =>
    some (QualType.plain CppType.u64)
  | .unary .deref sub =>
    (inferMiniExprTy st curNs usings mEnv sub).bind fun qt =>
      let sv := qt.stripRef
      match sv.ty with
      | .ptr inner | .uniquePtr inner | .optional inner => some inner
      | .expected ok _ => some ok
      | _ =>
        (resolveClassNameCanon? st curNs usings sv mEnv.enclosingClass?).bind fun clsCanon =>
          (lookupClassMethodRetTy? st clsCanon "__op_deref").orElse fun () =>
            lookupClassOperatorRetTy? st clsCanon .unaryDeref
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
      (resolveClassNameCanon? st curNs usings bt mEnv.enclosingClass?).bind fun clsCanon =>
        (lookupClassFieldInHierarchy? st clsCanon fld).map fun fty =>
          { fty with isConst := bt.stripRef.isConst || fty.isConst }
  | .arrow ptr fld =>
    (inferMiniExprTy st curNs usings mEnv ptr).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inner | .uniquePtr inner =>
        (resolveClassNameCanon? st curNs usings inner mEnv.enclosingClass?).bind fun clsCanon =>
          (lookupClassFieldInHierarchy? st clsCanon fld).map fun fty =>
            { fty with isConst := inner.isConst || fty.isConst }
      | _ => none
  | .index arr _ =>
    (inferMiniExprTy st curNs usings mEnv arr).bind fun aty =>
      let av := aty.stripRef
      match av.ty with
      | .ptr e | .array e _ | .span e | .boringArray e | .inplaceVector e _ => some e
      | _ =>
        (resolveClassNameCanon? st curNs usings av mEnv.enclosingClass?).bind fun clsCanon =>
          (lookupClassMethodRetTy? st clsCanon "__op_index").orElse fun () =>
            lookupClassOperatorRetTy? st clsCanon .index
  | .ctorCall ty _ => some ty
  | .stdMove sub =>
    (inferMiniExprTy st curNs usings mEnv sub).map fun qt =>
      QualType.plain (.rvalRef qt.stripRef)
  | .optSome (some t) _ | .optNone (some t) => some (QualType.plain (.optional t))
  | .optSome none v => (inferMiniExprTy st curNs usings mEnv v).map fun t =>
      QualType.plain (.optional { t.stripRef with isConst := false })
  | .expOk (some o) (some er) _ | .expErr (some o) (some er) _ =>
    some (QualType.plain (.expected o er))
  | .expOk none (some er) none =>
    some (QualType.plain (.expected (QualType.plain .void) er))
  | .expOk none (some er) (some v) =>
    (inferMiniExprTy st curNs usings mEnv v).map fun o =>
      QualType.plain (.expected { o.stripRef with isConst := false } er)
  | .tupleLit es =>
    (es.mapM (inferMiniExprTy st curNs usings mEnv)).map fun ts =>
      QualType.plain (.tuple (ts.map (·.stripRef)))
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
  | .stdCall "min" [t] _ | .stdCall "max" [t] _ | .stdCall "clamp" [t] _ =>
    some { t with isConst := false }
  | .stdCall "min" [] (a :: _) | .stdCall "max" [] (a :: _) | .stdCall "clamp" [] (a :: _) =>
    (inferMiniExprTy st curNs usings mEnv a).map fun t => { t.stripRef with isConst := false }
  | .stdCall "find" _ (rng :: _) =>
    (inferMiniExprTy st curNs usings mEnv rng).bind fun rt =>
      match rt.stripRef.ty with
      | .span elem | .array elem _ =>
        some (QualType.plain (.optional { elem with isConst := false }))
      | _ => some (QualType.plain (.optional (QualType.plain CppType.u64)))
  | .stdCall "find" _ [] => some (QualType.plain (.optional (QualType.plain CppType.u64)))
  | .stdCall "cpp0::is_a" _ _ => some (QualType.plain .bool)
  | .stdCall "cpp0::dyn_cast" [t] _ => some (QualType.plain (.ptr t))
  | .call fnPath isG _ =>
    if !isG && fnPath.length == 1 then
      if let some locTy := mEnv.locals.get? fnPath.head! then
        (resolveClassNameCanon? st curNs usings locTy mEnv.enclosingClass?).bind fun clsCanon =>
          (lookupClassMethodRetTy? st clsCanon "__op_call").orElse fun () =>
            lookupClassOperatorRetTy? st clsCanon .call
      else if let some clsCanon := lookupInNsTable st.nsClasses curNs usings fnPath isG then
        let cNs := st.concreteClassNs.getD clsCanon []
        let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
        let (fp, fg) := instFullPath cNs rawNm
        some (QualType.plain (.structTag fp fg))
      else
        let fnCanon? :=
          if st.concreteFns.contains fnPath.head! then some fnPath.head!
          else lookupInNsTable st.nsFns curNs usings fnPath isG
        let fromFn := fnCanon?.bind fun fc =>
          (st.concreteFns.get? fc).bind fun fds => fds.head?.map (·.retTy)
        fromFn.orElse fun () =>
          mEnv.enclosingClass?.bind fun encC =>
            lookupClassMethodRetTy? st encC fnPath.head!
    else if let some clsCanon := lookupInNsTable st.nsClasses curNs usings fnPath isG then
      let cNs := st.concreteClassNs.getD clsCanon []
      let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
      let (fp, fg) := instFullPath cNs rawNm
      some (QualType.plain (.structTag fp fg))
    else
      let fnCanon? :=
        if st.concreteFns.contains (manglePath fnPath) then some (manglePath fnPath)
        else lookupInNsTable st.nsFns curNs usings fnPath isG
      let fromFn := fnCanon?.bind fun fc =>
        (st.concreteFns.get? fc).bind fun fds => fds.head?.map (·.retTy)
      fromFn.orElse fun () =>
        if fnPath.length >= 2 then
          let clsPath := fnPath.dropLast
          let mNm := fnPath.getLast!
          (resolveClassNameCanon? st curNs usings (QualType.plain (.named clsPath isG))
            mEnv.enclosingClass?).bind fun cc => lookupClassMethodRetTy? st cc mNm
        else none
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
        (resolveClassNameCanon? st curNs usings ot mEnv.enclosingClass?).bind fun clsCanon =>
          lookupClassMethodRetTy? st clsCanon m
  | .arrowMethodCall ptr m _ =>
    (inferMiniExprTy st curNs usings mEnv ptr).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inner | .uniquePtr inner =>
        (resolveClassNameCanon? st curNs usings inner mEnv.enclosingClass?).bind fun clsCanon =>
          lookupClassMethodRetTy? st clsCanon m
      | _ => none
  | .callExpr callee _ =>
    (inferMiniExprTy st curNs usings mEnv callee).bind fun ct =>
      (resolveClassNameCanon? st curNs usings ct mEnv.enclosingClass?).bind fun clsCanon =>
        (lookupClassMethodRetTy? st clsCanon "__op_call").orElse fun () =>
          lookupClassOperatorRetTy? st clsCanon .call
  | _ => none

def applyAutoQual (autoPat : QualType) (inferred : QualType) : QualType :=
  match autoPat.ty with
  | .ref inner =>
    let base := { inferred.stripRef with isConst := inner.isConst || inferred.stripRef.isConst }
    QualType.plain (.ref base)
  | .rvalRef inner =>
    let base := { inferred.stripRef with isConst := inner.isConst || inferred.stripRef.isConst }
    QualType.plain (.rvalRef base)
  | .ptr inner =>
    match inferred.stripRef.ty with
    | .ptr elem =>
      QualType.plain (.ptr { elem with isConst := inner.isConst || elem.isConst })
    | _ => inferred.stripRef
  | _ => { inferred.stripRef with isConst := autoPat.isConst }

partial def exprIsLValMini (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (mEnv : MiniTypeEnv) (e : CppExpr) : Bool :=
  match e with
  | .var nm => mEnv.locals.contains nm ||
    (mEnv.enclosingClass?.bind (lookupClassFieldInHierarchy? st · nm)).isSome
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => exprIsLValMini st curNs usings mEnv b
  | .call _ _ _ | .methodCall _ _ _ | .arrowMethodCall _ _ _ =>
    match inferMiniExprTy st curNs usings mEnv e with
    | some qt => qt.isRef
    | none => false
  | _ => false

/-! ## Alias Template Expansion & Lambda Argument Desugaring Helpers -/

partial def qualifyPatternQualType (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (tparamNames : Std.HashSet String := {}) (qt : QualType) (fuel : Nat := 16) : QualType :=
  if fuel == 0 then qt
  else
    let go := qualifyPatternQualType st curNs usings tparamNames (fuel := fuel - 1)
    let qualTArg : TemplateArg → TemplateArg
      | .typeArg t => .typeArg (go t)
      | .packExpandType t => .packExpandType (go t)
      | other => other
    match qt.ty with
    | .ptr e => { qt with ty := .ptr (go e) }
    | .ref e => { qt with ty := .ref (go e) }
    | .rvalRef e => { qt with ty := .rvalRef (go e) }
    | .array e l => { qt with ty := .array (go e) l }
    | .arrayExpr e le => { qt with ty := .arrayExpr (go e) le }
    | .optional e => { qt with ty := .optional (go e) }
    | .expected o er => { qt with ty := .expected (go o) (go er) }
    | .span e => { qt with ty := .span (go e) }
    | .uniquePtr e => { qt with ty := .uniquePtr (go e) }
    | .boringArray e => { qt with ty := .boringArray (go e) }
    | .inplaceVector e c => { qt with ty := .inplaceVector (go e) c }
    | .inplaceVectorExpr e ce => { qt with ty := .inplaceVectorExpr (go e) ce }
    | .tuple ts => { qt with ty := .tuple (ts.map go) }
    | .fnPtr ret ps => { qt with ty := .fnPtr (go ret) (ps.map go) }
    | .named [nm] false =>
      if tparamNames.contains nm then qt
      else if let some tgt := usings.typeAliases.get? nm then
        qualifyPatternQualType st curNs usings tparamNames (composeQual qt.isConst tgt) (fuel - 1)
      else if let some (aNs, tgt) := lookupInNsTable st.nsAliases curNs usings [nm] false then
        qualifyPatternQualType st aNs (activeUsingsAt st aNs) tparamNames
          (composeQual qt.isConst tgt) (fuel - 1)
      else if let some clsC := lookupInNsTable st.nsClasses curNs usings [nm] false then
        { qt with ty := .structTag [clsC] false }
      else if let some enmC := lookupInNsTable st.nsEnums curNs usings [nm] false then
        { qt with ty := .enumTag [enmC] false }
      else qt
    | .named p isG =>
      if let some (aNs, tgt) := lookupInNsTable st.nsAliases curNs usings p isG then
        qualifyPatternQualType st aNs (activeUsingsAt st aNs) tparamNames
          (composeQual qt.isConst tgt) (fuel - 1)
      else if let some clsC := lookupInNsTable st.nsClasses curNs usings p isG then
        { qt with ty := .structTag [clsC] false }
      else if let some enmC := lookupInNsTable st.nsEnums curNs usings p isG then
        { qt with ty := .enumTag [enmC] false }
      else qt
    | .templateApp p isG args tail =>
      let args' := args.map qualTArg
      if let some clsC := lookupInNsTable st.nsClassTmpls curNs usings p isG then
        if let some td := st.classTmpls.get? clsC then
          let (fp, fg) := instFullPath td.defNs td.rawName
          { qt with ty := .templateApp fp fg args' tail }
        else { qt with ty := .templateApp p isG args' tail }
      else { qt with ty := .templateApp p isG args' tail }
    | _ => qt

partial def expandAliasAppInDeduce (st : MonoState) (defNs : List String)
    (defUsings : ScopeUsings) (tpath : List String) (isG : Bool) (ptargs : List TemplateArg)
    (tail : List String) (fuel : Nat := 16) : Except String (Option QualType) := do
  if fuel == 0 then return none
  let some aliasCanon := lookupInNsTable st.nsAliasTmpls defNs defUsings tpath isG
    | return none
  let some atd := st.aliasTmpls.get? aliasCanon | return none
  let mut tmap : Std.HashMap String QualType := {}
  let mut emap : Std.HashMap String CppExpr := {}
  let mut tpmap : Std.HashMap String (List QualType) := {}
  let mut epmap : Std.HashMap String (List CppExpr) := {}
  let mut rem := ptargs
  for tp in atd.params do
    match tp with
    | .typeParam nm defTy? =>
      match rem with
      | .typeArg ty :: rest => rem := rest; tmap := tmap.insert nm ty
      | [] =>
        if let some defRaw := defTy? then
          let env0 : SubstEnv := { typeMap := tmap, exprMap := emap }
          tmap := tmap.insert nm (← substQualType env0 defRaw)
        else return none
      | _ => return none
    | .nonTypeParam _ nm defVal? =>
      match rem with
      | .exprArg e :: rest => rem := rest; emap := emap.insert nm e
      | [] =>
        if let some defRaw := defVal? then
          let env0 : SubstEnv := { typeMap := tmap, exprMap := emap }
          emap := emap.insert nm (← substExpr env0 defRaw)
        else return none
      | _ => return none
    | .typePackParam nm =>
      let mut ts : List QualType := []
      for a in rem do
        if let .typeArg ty := a then ts := ts ++ [ty]
        else return none
      tpmap := tpmap.insert nm ts
      rem := []
    | .nonTypePackParam _ nm =>
      let mut es : List CppExpr := []
      for a in rem do
        if let .exprArg e := a then es := es ++ [e]
        else return none
      epmap := epmap.insert nm es
      rem := []
  if !rem.isEmpty then return none
  let env : SubstEnv := {
    typeMap := tmap, exprMap := emap, typePackMap := tpmap, valPackMap := {}, exprPackMap := epmap
  }
  let subTarget ← substQualType env atd.target
  let qualTarget := qualifyPatternQualType st atd.defNs atd.defUsings {} subTarget
  let withTail : QualType :=
    if tail.isEmpty then qualTarget
    else match qualTarget.ty with
      | .templateApp tp tg targs ttail => .mk (.templateApp tp tg targs (ttail ++ tail)) false
      | .structTag p g | .named p g | .unionTag p g => .mk (.named (p ++ tail) g) false
      | _ => qualTarget
  match withTail.ty with
  | .templateApp p2 g2 args2 tail2 =>
    if let some further ← expandAliasAppInDeduce st atd.defNs atd.defUsings p2 g2 args2 tail2
        (fuel - 1) then
      pure (some (composeQual withTail.isConst further))
    else
      pure (some withTail)
  | _ => pure (some withTail)

private def isMemBackedMiniExpr (mEnv : MiniTypeEnv) : CppExpr → Bool
  | .var nm => mEnv.memBacked.contains nm ||
    (match mEnv.locals.get? nm with
     | some qt => qt.isRef || (qt.ty matches .array _ _)
     | none => false)
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => isMemBackedMiniExpr mEnv b
  | _ => false

private def checkFreeIdentMini (st : MonoState) (mEnv : MiniTypeEnv) (bound : Std.HashSet String)
    (nm : String) (isCallCallee : Bool) (acc : List String × Bool) : List String × Bool :=
  if bound.contains nm then acc
  else if mEnv.locals.contains nm && nm != "this" then
    (if acc.1.contains nm then acc.1 else acc.1 ++ [nm], acc.2)
  else match mEnv.enclosingClass? with
    | some clsCanon =>
      let isFld := (lookupClassFieldInHierarchy? st clsCanon nm).isSome
      let isMeth := isCallCallee && (lookupClassMethodRetTy? st clsCanon nm).isSome
      if isFld || isMeth then (acc.1, true) else acc
    | none => acc

mutual
  private partial def scanFreeExpr (st : MonoState) (mEnv : MiniTypeEnv)
      (b : Std.HashSet String) (a : List String × Bool) (e : CppExpr) : List String × Bool :=
    match e with
    | .thisExpr => (a.1, true)
    | .var nm => checkFreeIdentMini st mEnv b nm false a
    | .call [nm] false args =>
      let a1 := checkFreeIdentMini st mEnv b nm true a
      args.foldl (scanFreeExpr st mEnv b) a1
    | _ => AstMap.foldExprChildren (scanFreeExpr st mEnv b) a e

  private partial def scanFreeLVal (st : MonoState) (mEnv : MiniTypeEnv)
      (b : Std.HashSet String) (a : List String × Bool) (lv : CppLVal) : List String × Bool :=
    match lv with
    | .var nm => checkFreeIdentMini st mEnv b nm false a
    | .dot sub _ => scanFreeLVal st mEnv b a sub
    | _ => AstMap.foldLValExprs (scanFreeExpr st mEnv b) a lv

  private partial def scanFreeStmt (st : MonoState) (mEnv : MiniTypeEnv)
      (b : Std.HashSet String) (a : List String × Bool) (s : CppStmt) :
      (List String × Bool) × Std.HashSet String :=
    let a0 := match s with
      | .callStmt _ [nm] false _ => checkFreeIdentMini st mEnv b nm true a
      | _ => a
    AstMap.foldStmtScoped (scanFreeExpr st mEnv) (scanFreeLVal st mEnv)
      (scanFreeStmt st mEnv) (scanFreeStmtList st mEnv) b a0 s

  private partial def scanFreeStmtList (st : MonoState) (mEnv : MiniTypeEnv)
      (b : Std.HashSet String) (a : List String × Bool) (stmts : List CppStmt) :
      (List String × Bool) × Std.HashSet String :=
    stmts.foldl (fun (acc1, bnd) st1 => scanFreeStmt st mEnv bnd acc1 st1) (a, b)
end

private def scanFreeInLambdaBody (st : MonoState) (mEnv : MiniTypeEnv)
    (bound : Std.HashSet String) (ss : List CppStmt) (acc : List String × Bool) :
    List String × Bool :=
  (scanFreeStmtList st mEnv bound acc ss).1

mutual
  private partial def rwCapExpr (st : MonoState) (mEnv : MiniTypeEnv)
      (valCaps refCaps : Std.HashSet String) (hasThis : Bool)
      (b : Std.HashSet String) (e : CppExpr) : CppExpr :=
    match e with
    | .thisExpr => if hasThis then .arrow .thisExpr "__cap_this" else .thisExpr
    | .var nm =>
      if b.contains nm then .var nm
      else if valCaps.contains nm then .arrow .thisExpr s!"__cap_{nm}"
      else if refCaps.contains nm then .unary .deref (.arrow .thisExpr s!"__cap_{nm}")
      else if hasThis then
        match mEnv.enclosingClass? with
        | some clsC =>
          if (lookupClassFieldInHierarchy? st clsC nm).isSome then
            .arrow (.arrow .thisExpr "__cap_this") nm
          else .var nm
        | none => .var nm
      else .var nm
    | .call [nm] false args =>
      let args' := args.map (rwCapExpr st mEnv valCaps refCaps hasThis b)
      if b.contains nm then .call [nm] false args'
      else if valCaps.contains nm then .callExpr (.arrow .thisExpr s!"__cap_{nm}") args'
      else if refCaps.contains nm then
        .callExpr (.unary .deref (.arrow .thisExpr s!"__cap_{nm}")) args'
      else if hasThis then
        match mEnv.enclosingClass? with
        | some clsC =>
          if (lookupClassMethodRetTy? st clsC nm).isSome then
            .arrowMethodCall (.arrow .thisExpr "__cap_this") nm args'
          else if (lookupClassFieldInHierarchy? st clsC nm).isSome then
            .callExpr (.arrow (.arrow .thisExpr "__cap_this") nm) args'
          else .call [nm] false args'
        | none => .call [nm] false args'
      else .call [nm] false args'
    | other =>
      AstMap.mapExprChildrenM (m := Id) (rwCapExpr st mEnv valCaps refCaps hasThis b) other

  private partial def rwCapLVal (st : MonoState) (mEnv : MiniTypeEnv)
      (valCaps refCaps : Std.HashSet String) (hasThis : Bool)
      (b : Std.HashSet String) (lv : CppLVal) : CppLVal :=
    match lv with
    | .var nm =>
      if b.contains nm then .var nm
      else if valCaps.contains nm then .arrow .thisExpr s!"__cap_{nm}"
      else if refCaps.contains nm then .deref (.arrow .thisExpr s!"__cap_{nm}")
      else if hasThis then
        match mEnv.enclosingClass? with
        | some clsC =>
          if (lookupClassFieldInHierarchy? st clsC nm).isSome then
            .arrow (.arrow .thisExpr "__cap_this") nm
          else .var nm
        | none => .var nm
      else .var nm
    | .dot sub fld => .dot (rwCapLVal st mEnv valCaps refCaps hasThis b sub) fld
    | other =>
      AstMap.mapLValExprsM (m := Id) (rwCapExpr st mEnv valCaps refCaps hasThis b) other

  private partial def rwCapStmt (st : MonoState) (mEnv : MiniTypeEnv)
      (valCaps refCaps : Std.HashSet String) (hasThis : Bool)
      (b : Std.HashSet String) (s : CppStmt) : CppStmt × Std.HashSet String :=
    AstMap.mapStmtScoped (rwCapExpr st mEnv valCaps refCaps hasThis)
      (rwCapLVal st mEnv valCaps refCaps hasThis)
      (rwCapStmt st mEnv valCaps refCaps hasThis)
      (rwCapStmtList st mEnv valCaps refCaps hasThis) b s

  private partial def rwCapStmtList (st : MonoState) (mEnv : MiniTypeEnv)
      (valCaps refCaps : Std.HashSet String) (hasThis : Bool)
      (b : Std.HashSet String) (stmts : List CppStmt) : List CppStmt × Std.HashSet String :=
    stmts.foldl (fun (acc, bnd) s =>
      let (s', bnd') := rwCapStmt st mEnv valCaps refCaps hasThis bnd s
      (acc ++ [s'], bnd')) ([], b)
end

private def rewriteLambdaBodyCaps (st : MonoState) (mEnv : MiniTypeEnv)
    (valCaps refCaps : Std.HashSet String) (hasThis : Bool)
    (bound : Std.HashSet String) (ss : List CppStmt) : List CppStmt :=
  (rwCapStmtList st mEnv valCaps refCaps hasThis bound ss).1

mutual
  private partial def collectMiniRetStmt (st : MonoState) (curNs : List String)
      (usings : ScopeUsings) (env : MiniTypeEnv) (s : CppStmt) :
      List (Option QualType) × MiniTypeEnv :=
    match s with
    | .block xs => (collectMiniReturnTys st curNs usings env xs, env)
    | .decl ty nm _ | .ctorDecl ty nm _ =>
      ([], { env with locals := env.locals.insert nm ty })
    | .autoDecl ty nm init =>
      let env' := match inferMiniExprTy st curNs usings env init with
        | some inf => { env with locals := env.locals.insert nm (applyAutoQual ty inf) }
        | none => env
      ([], env')
    | .ifStmt _ t e? | .ifConstexprStmt _ t e? =>
      let r1 := (collectMiniRetStmt st curNs usings env t).1
      let r2 := match e? with
        | some el => (collectMiniRetStmt st curNs usings env el).1
        | none => []
      (r1 ++ r2, env)
    | .whileStmt _ b | .doWhileStmt b _ => ((collectMiniRetStmt st curNs usings env b).1, env)
    | .forStmt i? _ _ b =>
      let env1 := match i? with
        | some is => (collectMiniRetStmt st curNs usings env is).2
        | none => env
      ((collectMiniRetStmt st curNs usings env1 b).1, env)
    | .switchStmt _ arms =>
      (arms.foldl (fun acc a => acc ++ collectMiniReturnTys st curNs usings env a.body) [], env)
    | .labelStmt _ inner => collectMiniRetStmt st curNs usings env inner
    | .retStmt [] => ([none], env)
    | .retStmt [e] =>
      match inferMiniExprTy st curNs usings env e with
      | some qt =>
        let v := { qt.stripRef with isConst := false }
        if v.ty == .void then ([none], env) else ([some v], env)
      | none => ([], env)
    | _ => ([], env)

  private partial def collectMiniReturnTys (st : MonoState) (curNs : List String)
      (usings : ScopeUsings) (mEnv : MiniTypeEnv) (xs : List CppStmt) : List (Option QualType) :=
    (xs.foldl (fun (acc, e) s =>
      let (rs, e') := collectMiniRetStmt st curNs usings e s
      (acc ++ rs, e')) ([], mEnv)).1
end

private partial def isMoveOnlyMiniTy (st : MonoState) (qt : QualType) (fuel : Nat := 8) : Bool :=
  if fuel == 0 || qt.isAnyRef then false
  else match qt.ty with
  | .uniquePtr _ | .boringArray _ => true
  | .structTag p _ | .named p _ =>
    let k := manglePath p
    match lookupClassDeclAny? st k with
    | some cd =>
      let hasDelCopy := cd.ctors.any fun c =>
        c.isDeleted && c.params.length == 1 && !c.params.head!.ty.isRValRef
      let hasUserDtorNoCopy :=
        (cd.dtor.map (fun d => !d.isDefaulted) |>.getD false) &&
        !cd.ctors.any (fun c => !c.isDeleted && c.params.length == 1 &&
          !c.params.head!.ty.isRValRef)
      hasDelCopy || hasUserDtorNoCopy ||
        cd.fields.any (fun f => isMoveOnlyMiniTy st f.ty (fuel - 1))
    | none => false
  | _ => false

def mkMemBackedSet (params : List ParamDecl) : Std.HashSet String :=
  params.foldl (fun acc p =>
    match p.name with
    | some nm => if p.ty.isRef || (p.ty.ty matches .array _ _) then acc.insert nm else acc
    | none => acc) {}

/-- Desugar a concrete `.lambda` expression passed as an argument to a template call so
`inferMiniExprTy` + `deduceFnTemplateBindings` see a concrete closure `ClassDecl`. -/
def desugarLambdaArgInMono (curNs : List String) (usings : ScopeUsings) (mEnv : MiniTypeEnv)
    (e : CppExpr) : MonoM CppExpr := do
  let .lambda defCap caps ps rt? isMut body := e | return e
  let st0 ← get
  let mut namedPs : List ParamDecl := []
  let mut paramBound : Std.HashSet String := {}
  for i in [:ps.length] do
    let p := ps[i]!
    if p.ty.hasAuto then
      throw "generic 'auto' lambda parameters are not supported in C++0"
    let pnm := p.name.getD s!"__lp_{i}"
    if p.name.isSome && paramBound.contains pnm then
      throw s!"duplicate parameter '{pnm}' in lambda parameter list"
    if p.name.isSome then paramBound := paramBound.insert pnm
    namedPs := namedPs ++ [{ p with name := some pnm }]
  let mut expBound := paramBound
  let mut hasExpThis := false
  for c in caps do
    match c with
    | .thisCap => hasExpThis := true
    | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ =>
      if paramBound.contains nm then
        throw s!"lambda parameter '{nm}' shadows explicit capture '{nm}'"
      expBound := expBound.insert nm
  let (scanVars, scanThis) :=
    if defCap == .none then ([], false)
    else scanFreeInLambdaBody st0 mEnv expBound body ([], false)
  let mut allCaps := caps
  if !hasExpThis && scanThis then allCaps := allCaps ++ [.thisCap]
  for v in scanVars do
    match defCap with
    | .byVal => allCaps := allCaps ++ [.byVal v]
    | .byRef => allCaps := allCaps ++ [.byRef v]
    | .none => pure ()
  let mut fields : List CppFieldDecl := []
  let mut ctorParams : List ParamDecl := []
  let mut ctorInits : List MemberInit := []
  let mut ctorCallArgs : List CppExpr := []
  let mut valCaps : Std.HashSet String := {}
  let mut refCaps : Std.HashSet String := {}
  let mut hasThisCap := false
  let mut capLocals : Std.HashMap String QualType := {}
  for idx in [:allCaps.length] do
    let c := allCaps[idx]!
    let pArgNm := s!"__cp_{idx}"
    match c with
    | .thisCap =>
      let some thisPtrTy := mEnv.locals.get? "this"
        | throw "'this' cannot be captured outside a non-static class member function"
      hasThisCap := true
      fields := fields ++ [{ name := some "__cap_this", ty := thisPtrTy }]
      ctorParams := ctorParams ++ [{ ty := thisPtrTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := "__cap_this", args := [.var pArgNm] }]
      ctorCallArgs := ctorCallArgs ++ [.thisExpr]
    | .byVal nm =>
      let some locTy := mEnv.locals.get? nm
        | throw s!"cannot capture unbound local variable '{nm}' by value"
      let valTy := { locTy.stripRef with isConst := false }
      let fldNm := s!"__cap_{nm}"
      valCaps := valCaps.insert nm
      fields := fields ++ [{ name := some fldNm, ty := valTy }]
      ctorParams := ctorParams ++ [{ ty := valTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
      ctorCallArgs := ctorCallArgs ++ [.var nm]
      capLocals := capLocals.insert nm { valTy with isConst := !isMut }
    | .initVal nm ie =>
      let some infTy := inferMiniExprTy st0 curNs usings mEnv ie
        | throw s!"cannot deduce init-capture '{nm}' type"
      let valTy := { infTy.stripRef with isConst := false }
      let fldNm := s!"__cap_{nm}"
      valCaps := valCaps.insert nm
      let isMo := isMoveOnlyMiniTy st0 valTy
      let useMove := isMo && !exprIsLValMini st0 curNs usings mEnv ie
      let pTy := if useMove then QualType.plain (.rvalRef valTy) else valTy
      let initArg := if useMove then CppExpr.stdMove (.var pArgNm) else .var pArgNm
      fields := fields ++ [{ name := some fldNm, ty := valTy }]
      ctorParams := ctorParams ++ [{ ty := pTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [initArg] }]
      ctorCallArgs := ctorCallArgs ++ [ie]
      capLocals := capLocals.insert nm { valTy with isConst := !isMut }
    | .byRef nm =>
      let some locTy := mEnv.locals.get? nm
        | throw s!"cannot capture unbound local variable '{nm}' by reference"
      let isMem := mEnv.memBacked.contains nm || locTy.isRef || (locTy.ty matches .array _ _)
      if !isMem then
        throw (s!"capture-by-reference '[&{nm}]' of non-memory-backed variable '{nm}' is " ++
          "not supported without stackalloc (pass 'T *' or 'T &', or capture by value)")
      let pointee := locTy.stripRef
      let ptrTy := QualType.plain (.ptr pointee)
      let fldNm := s!"__cap_{nm}"
      refCaps := refCaps.insert nm
      fields := fields ++ [{ name := some fldNm, ty := ptrTy }]
      ctorParams := ctorParams ++ [{ ty := ptrTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
      ctorCallArgs := ctorCallArgs ++ [.unary .addrOf (.var nm)]
      capLocals := capLocals.insert nm (QualType.plain (.ref pointee))
    | .initRef nm ie =>
      let some infTy := inferMiniExprTy st0 curNs usings mEnv ie
        | throw s!"cannot deduce reference init-capture '{nm}' type"
      if !exprIsLValMini st0 curNs usings mEnv ie then
        throw s!"reference init-capture '[&{nm} = ...]' requires an lvalue initializer"
      if !isMemBackedMiniExpr mEnv ie then
        throw s!"reference init-capture '[&{nm} = ...]' requires memory-backed storage"
      let pointee := infTy.stripRef
      let ptrTy := QualType.plain (.ptr pointee)
      let fldNm := s!"__cap_{nm}"
      refCaps := refCaps.insert nm
      fields := fields ++ [{ name := some fldNm, ty := ptrTy }]
      ctorParams := ctorParams ++ [{ ty := ptrTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
      ctorCallArgs := ctorCallArgs ++ [.unary .addrOf ie]
      capLocals := capLocals.insert nm (QualType.plain (.ref pointee))
  let seqId := st0.nextLambdaId
  let rawClsNm := s!"__MonoLambda_{seqId}"
  let canonClsNm := manglePath (curNs ++ [rawClsNm])
  let (fp, fg) := instFullPath curNs rawClsNm
  let rwBody := rewriteLambdaBodyCaps st0 mEnv valCaps refCaps hasThisCap paramBound body
  let mut bLocals := capLocals
  for p in namedPs do
    if let some pnm := p.name then bLocals := bLocals.insert pnm p.ty
  let bodyMini : MiniTypeEnv := { locals := bLocals }
  let retTy : QualType := match rt? with
    | some rt => rt
    | none =>
      match collectMiniReturnTys st0 curNs usings bodyMini body with
      | some t :: _ => t
      | _ => QualType.plain .void
  let ctorDecl : CtorDecl := {
    className := rawClsNm, params := ctorParams, inits := ctorInits
    body := some [], isInline := true
  }
  let opCallDecl : MethodDecl := {
    name := "__op_call", retTy, params := namedPs
    body := some rwBody, isConst := !isMut, isStatic := false, isInline := true
  }
  let invokeMethods : List MethodDecl :=
    if allCaps.isEmpty then
      let invPs := namedPs.map fun p => { p with defaultVal := none }
      [{
        name := "__invoke", retTy, params := invPs
        body := some rwBody, isConst := false, isStatic := true, isInline := false
      }]
    else []
  let finalCd : ClassDecl := {
    name := rawClsNm, isClass := false, fields
    ctors := [ctorDecl], methods := opCallDecl :: invokeMethods
    isLambdaClosure := true, friendOfClass := mEnv.enclosingClass?
  }
  modify fun s => {
    s with
    nextLambdaId := seqId + 1
    nsClasses := insertNsMap s.nsClasses (manglePath curNs) rawClsNm canonClsNm
    concreteClasses := s.concreteClasses.insert canonClsNm finalCd
    concreteClassNs := s.concreteClassNs.insert canonClsNm curNs
    constEnv := s.constEnv.registerClassLayout canonClsNm finalCd
    mangleReg := s.mangleReg.recordUserName canonClsNm
    pendingClasses := s.pendingClasses ++ [(curNs, .classDecl finalCd)]
  }
  pure (.ctorCall (QualType.plain (.structTag fp fg)) ctorCallArgs)

def desugarLambdaArgs (curNs : List String) (usings : ScopeUsings) (mEnv : MiniTypeEnv)
    (args : List CppExpr) : MonoM (List CppExpr) :=
  args.mapM (desugarLambdaArgInMono curNs usings mEnv)

/-! ## Phase 1, Out-of-Line & Post-Pass Helpers -/

def hasAnyPackParam (params : List TemplateParam) : Bool :=
  params.any fun
    | .typePackParam _ | .nonTypePackParam _ _ => true
    | _ => false

def stripTopValueConst (qt : QualType) : QualType :=
  if qt.isAnyRef then qt else { qt with isConst := false }

def sameTmplParamKind : TemplateParam → TemplateParam → Bool
  | .typeParam _ _, .typeParam _ _ => true
  | .nonTypeParam t1 _ _, .nonTypeParam t2 _ _ => stripTopValueConst t1 == stripTopValueConst t2
  | .typePackParam _, .typePackParam _ => true
  | .nonTypePackParam t1 _, .nonTypePackParam t2 _ => stripTopValueConst t1 == stripTopValueConst t2
  | _, _ => false

def sameRawFnTmplSig (ps1 ps2 : List TemplateParam) (fd1 fd2 : FnDecl) : Bool :=
  ps1.length == ps2.length &&
  (ps1.zip ps2).all (fun (a, b) => sameTmplParamKind a b) &&
  fd1.params.length == fd2.params.length &&
  (fd1.params.zip fd2.params).all fun (a, b) =>
    stripTopValueConst a.ty == stripTopValueConst b.ty

def sameMethodSig (e m : MethodDecl) : Bool :=
  e.name == m.name && e.isConst == m.isConst &&
  e.params.length == m.params.length &&
  (e.params.zip m.params).all fun (a, b) =>
    canonQualEq (stripTopValueConst a.ty) (stripTopValueConst b.ty)

def buildMemberTmplEntries (clsCanon : String) (defNs : List String)
    (defUsings : ScopeUsings) (localName : String)
    (clsConstLocs : Std.HashMap String (QualType × Int) := {})
    (tms : List (List TemplateParam × MethodDecl)) : List MemberTmplEntry := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  let mut out : List MemberTmplEntry := []
  for (mtps, md) in tms do
    let k := counts.getD md.name 0
    counts := counts.insert md.name (k + 1)
    out := out ++ [{
      clsCanon, clsDefNs := defNs, clsDefUsings := defUsings
      clsLocalName := localName, tparams := mtps, md, ovIdx := k, clsConstLocs
    }]
  return out

def phase1ExplicitArgsMatch (st : MonoState) (nsA : List String) (uA : ScopeUsings)
    (argsA : List TemplateArg) (nsB : List String) (uB : ScopeUsings)
    (argsB : List TemplateArg) : Bool :=
  argsA.length == argsB.length &&
  (argsA.zip argsB).all fun (a, b) =>
    match a, b with
    | .typeArg t1, .typeArg t2 =>
      let q1 := qualifyPatternQualType st nsA uA {} t1
      let q2 := qualifyPatternQualType st nsB uB {} t2
      canonQualEq (resolveConstAlias st.constEnv q1) (resolveConstAlias st.constEnv q2)
    | .exprArg e1, .exprArg e2 =>
      match evalConstInt st.constEnv {} 1024 e1, evalConstInt st.constEnv {} 1024 e2 with
      | .ok v1, .ok v2 => v1 == v2
      | _, _ => e1 == e2
    | _, _ => a == b

def qualPatternArg (st : MonoState) (ns : List String) (u : ScopeUsings)
    (tpNames : Std.HashSet String) : TemplateArg → TemplateArg
  | .typeArg t => .typeArg (qualifyPatternQualType st ns u tpNames t)
  | .packExpandType t => .packExpandType (qualifyPatternQualType st ns u tpNames t)
  | other => other

def tparamNameSet (tps : List TemplateParam) : Std.HashSet String :=
  tps.foldl (fun s tp => match tp with
    | .typeParam n _ | .typePackParam n | .nonTypeParam _ n _ | .nonTypePackParam _ n =>
      s.insert n) {}

def phase1PartialArgsMatch (st : MonoState) (nsA : List String) (uA : ScopeUsings)
    (tpsA : List TemplateParam) (argsA : List TemplateArg) (nsB : List String) (uB : ScopeUsings)
    (tpsB : List TemplateParam) (argsB : List TemplateArg) : Bool :=
  if tpsA.length != tpsB.length || !(tpsA.zip tpsB).all (fun (a, b) => sameTmplParamKind a b)
  then false
  else
    let qA := argsA.map (qualPatternArg st nsA uA (tparamNameSet tpsA))
    let qB := argsB.map (qualPatternArg st nsB uB (tparamNameSet tpsB))
    let resA := fun p isG => lookupInNsTable st.nsClassTmpls nsA uA p isG
    let resB := fun p isG => lookupInNsTable st.nsClassTmpls nsB uB p isG
    let expA := expandAliasAppInDeduce st nsA uA
    let expB := expandAliasAppInDeduce st nsB uB
    classSpecSubsumes st.mangleReg.instOrigin resA st.constEnv tpsA qA tpsB qB expA &&
    classSpecSubsumes st.mangleReg.instOrigin resB st.constEnv tpsB qB tpsA qA expB

def mergeOutOfLineMethod (ms : List MethodDecl) (fd : FnDecl) : List MethodDecl := Id.run do
  let mut matched := false
  let mut out : List MethodDecl := []
  for m in ms do
    let sigOk := m.name == fd.name && m.isConst == fd.isConstMethod &&
      m.params.length == fd.params.length &&
      (m.params.zip fd.params).all fun (a, b) =>
        canonQualEq (stripTopValueConst a.ty) (stripTopValueConst b.ty)
    if !matched && sigOk && m.body.isNone then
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

def mkClassMiniEnv (defNs : List String) (localName : String) (isUnion : Bool)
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
  return { locals := locs, enclosingClass? := some clsCanon, memBacked := mkMemBackedSet params }

def mkOutOfLineMiniEnv (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (isStatic isConstThis : Bool) (params : List ParamDecl) : MiniTypeEnv :=
  let clsCanon? := resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false))
  match clsCanon? with
  | some clsCanon =>
    let cd? := lookupClassDeclAny? st clsCanon
    let cNs := st.concreteClassNs.getD clsCanon curNs
    let rawNm := cd?.map (·.name) |>.getD clsCanon
    let isU := cd?.map (·.isUnion) |>.getD false
    let flds := cd?.map (·.fields) |>.getD []
    let base := mkClassMiniEnv cNs rawNm isU clsCanon flds isConstThis params
    if isStatic then { base with locals := base.locals.erase "this" } else base
  | none =>
    {
      locals := params.foldl (fun m p =>
        match p.name with | some nm => m.insert nm p.ty | none => m) {}
      memBacked := mkMemBackedSet params
    }

def classConstLocsAt (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qc : List String) : Std.HashMap String (QualType × Int) :=
  match resolveClassNameCanon? st curNs usings (QualType.plain (.named qc false)) with
  | some clsCanon =>
    match lookupClassDeclAny? st clsCanon with
    | some cd =>
      cd.consts.foldl (fun m c =>
        match evalConstIntWithTypedLocals st.constEnv m 1024 c.init with
        | .ok v => m.insert c.name (c.ty, normalizeConstForTy st.constEnv c.ty v)
        | .error _ => m) {}
    | none => {}
  | none => {}

def miniEnvOfConstLocs (locs : Std.HashMap String (QualType × Int))
    (encCls? : Option String := none) : MiniTypeEnv :=
  {
    locals := locs.toList.foldl (fun m (k, (qt, _)) => m.insert k qt) {}
    enclosingClass? := encCls?
  }

def registerConstexprMethodInEnv (ce : ConstEvalEnv) (curNs : List String)
    (canonCls localCls : String) (md : MethodDecl) : ConstEvalEnv :=
  if md.isConstexpr && md.isStatic then
    match md.body with
    | some body =>
      let ent : ConstEvalFn := {
        name := md.name, curNs, retTy := md.retTy, params := md.params, body
      }
      let q := String.intercalate "::" (curNs ++ [localCls, md.name])
      {
        ce with
        fns := ce.fns.insert s!"{canonCls}__{md.name}" ent
          |>.insert s!"{canonCls}::{md.name}" ent
          |>.insert s!"{localCls}::{md.name}" ent
          |>.insert q ent
      }
    | none => ce
  else ce

def drainPending : MonoM (List CppDecl × List CppDecl) := do
  let st ← get
  let clsDecls := st.pendingClasses.map fun (ns, d) => wrapInNs ns d
  let fnDecls := st.pendingFns.map fun (ns, d) => wrapInNs ns d
  modify fun s => { s with pendingClasses := [], pendingFns := [] }
  pure (clsDecls, fnDecls)

def wrapInScope (ns : List String) (inExternC : Bool) (d : CppDecl) : CppDecl :=
  let d1 := if inExternC then .externCDecl [d] else d
  wrapInNs ns d1

partial def attachLateMemberMethods (extra : Std.HashMap String (List MethodDecl))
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
          let missing := ms.filter fun m => !cd.methods.any (sameMethodSig · m)
          if missing.isEmpty then d
          else .classDecl { cd with methods := cd.methods ++ missing }
    | other => other

/-! ## Phase 1 Declaration Collectors -/

def attachOutOfLineToClass (curNs : List String) (usings : ScopeUsings)
    (qc : List String) (tparams : List TemplateParam) (clsArgs : List TemplateArg)
    (attachPrimary : ClassTemplateDef → ClassTemplateDef)
    (attachSpec : ClassSpecDef → ClassSpecDef) : MonoM Unit := do
  let st ← get
  let some tmplCanon := lookupInNsTable st.nsClassTmpls curNs usings qc false
    | throw s!"unknown class template '{String.intercalate "::" qc}' in out-of-line definition"
  let some td := st.classTmpls.get? tmplCanon
    | throw s!"internal error: missing class template '{tmplCanon}'"
  if tparams.isEmpty then
    let mut found := false
    let mut explicit' : List ClassSpecDef := []
    for es in td.explicitSpecs do
      if !es.cd.isForwardDecl &&
          phase1ExplicitArgsMatch st es.defNs es.defUsings es.specArgs curNs usings clsArgs then
        found := true
        explicit' := explicit' ++ [attachSpec es]
      else
        explicit' := explicit' ++ [es]
    if found then
      let td' := { td with explicitSpecs := explicit' }
      modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon td' }
      return ()
  let mut matchedPartial := false
  let mut partial' : List ClassSpecDef := []
  for ps in td.partialSpecs do
    if !ps.cd.isForwardDecl &&
        phase1PartialArgsMatch st ps.defNs ps.defUsings ps.params ps.specArgs
          curNs usings tparams clsArgs then
      matchedPartial := true
      partial' := partial' ++ [attachSpec ps]
    else
      partial' := partial' ++ [ps]
  if matchedPartial then
    modify fun s =>
      { s with classTmpls := s.classTmpls.insert tmplCanon { td with partialSpecs := partial' } }
    return ()
  if !hasAnyPackParam td.params &&
      (tparams.length != td.params.length || clsArgs.length != td.params.length) then
    throw (s!"out-of-line definition for '{tmplCanon}' template parameter count mismatch " ++
      s!"(expected {td.params.length})")
  modify fun s => { s with classTmpls := s.classTmpls.insert tmplCanon (attachPrimary td) }

def collectPhase1Enum (curNs : List String) (nsKey : String) (ed : EnumClassDecl) :
    MonoM Unit := do
  let st ← get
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
      let canon := manglePath (curNs ++ [enm])
      let qk := String.intercalate "::" (curNs ++ [enm, it.name])
      let mk := manglePath (curNs ++ [enm, it.name])
      let itemTy : QualType :=
        if ed.isScoped then QualType.mkConst (.enumTag [canon] false)
        else { baseTy with isConst := true }
      consts := consts.insert s!"{enm}::{it.name}" nv |>.insert qk nv |>.insert mk nv
      constTys := constTys.insert s!"{enm}::{it.name}" itemTy |>.insert qk itemTy
        |>.insert mk itemTy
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

def collectPhase1Constexpr (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (cd : ConstexprDecl) : MonoM Unit := do
  let st ← get
  let canon := manglePath (curNs ++ [cd.name])
  let qual := String.intercalate "::" (curNs ++ [cd.name])
  let qty := qualifyPatternQualType st curNs curUsings {} cd.ty
  if let .ok v := evalConstInt st.constEnv {} 1024 cd.init then
    let nv := normalizeConstForTy st.constEnv qty v
    modify fun s => {
      s with
      mangleReg := s.mangleReg.recordUserName canon
      nsConstVars := insertNsMap s.nsConstVars nsKey cd.name qty
      constEnv := {
        s.constEnv with
        consts := s.constEnv.consts.insert cd.name nv |>.insert canon nv |>.insert qual nv
        constTys := s.constEnv.constTys.insert cd.name qty |>.insert canon qty
          |>.insert qual qty
      }
    }

def collectPhase1ConstTable (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (td : CppConstTableDecl) : MonoM Unit := do
  let st ← get
  let canon := manglePath (curNs ++ [td.name])
  let qual := String.intercalate "::" (curNs ++ [td.name])
  let elemTy := qualifyPatternQualType st curNs curUsings {} td.elemTy
  let tblLen := match td.lenExpr with
    | some le =>
      match evalConstInt st.constEnv {} 1024 le with
      | .ok v => if v >= 0 then v.toNat else td.init.length
      | .error _ => td.init.length
    | none =>
      match td.strInit with
      | some s => s.length + 1
      | none => td.init.length
  let tblTy := QualType.mkConst (.array { elemTy with isConst := true } (some tblLen))
  modify fun s => {
    s with
    mangleReg := s.mangleReg.recordUserName canon
    nsConstVars := insertNsMap s.nsConstVars nsKey td.name tblTy
    constEnv := {
      s.constEnv with
      constTys := s.constEnv.constTys.insert td.name tblTy |>.insert canon tblTy
        |>.insert qual tblTy
    }
  }

def collectPhase1Class (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (cd : ClassDecl) : MonoM Unit := do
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
      let mut clsLocs : Std.HashMap String (QualType × Int) := {}
      for c in cd.consts do
        let cty := qualifyPatternQualType s1 curNs curUsings {} c.ty
        if let .ok v := evalConstIntWithTypedLocals s1.constEnv clsLocs 1024 c.init then
          let nv := normalizeConstForTy s1.constEnv cty v
          clsLocs := clsLocs.insert c.name (cty, nv)
          s1 := {
            s1 with
            constEnv := {
              s1.constEnv with
              consts := s1.constEnv.consts.insert s!"{cd.name}::{c.name}" nv
                |>.insert s!"{canon}::{c.name}" nv |>.insert s!"{canon}__{c.name}" nv
              constTys := s1.constEnv.constTys.insert s!"{cd.name}::{c.name}" cty
                |>.insert s!"{canon}::{c.name}" cty
            }
          }
      let mut ce := s1.constEnv
      for md in cd.methods do
        ce := registerConstexprMethodInEnv ce curNs canon cd.name md
      s1 := { s1 with constEnv := ce }
      if !cd.templateMethods.isEmpty then
        let ents :=
          buildMemberTmplEntries canon curNs curUsings cd.name clsLocs cd.templateMethods
        s1 := { s1 with classTmplMethods := s1.classTmplMethods.insert canon ents }
    return s1

def collectPhase1Fn (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (fd : FnDecl) : MonoM Unit := do
  let st ← get
  if fd.qualClass.isNone then
    let canon := if fd.isExternC then fd.name else manglePath (curNs ++ [fd.name])
    let prev := st.concreteFns.getD canon []
    modify fun s => Id.run do
      let mut ce := s.constEnv
      if fd.isConstexpr then
        if let some body := fd.body then
          let ent : ConstEvalFn := {
            name := fd.name, curNs, retTy := fd.retTy, params := fd.params, body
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
  else if fd.isConstexpr && fd.isStatic then
    if let some body := fd.body then
      if let some qc := fd.qualClass then
        let clsCanon? :=
          (lookupInNsTable st.nsClasses curNs curUsings qc false).orElse fun () =>
            let m := manglePath qc
            if st.concreteClasses.contains m then some m else none
        if let some clsCanon := clsCanon? then
          let ent : ConstEvalFn := {
            name := fd.name, curNs, retTy := fd.retTy, params := fd.params, body
          }
          modify fun s => {
            s with
            constEnv := {
              s.constEnv with
              fns := s.constEnv.fns.insert s!"{clsCanon}__{fd.name}" ent
                |>.insert s!"{clsCanon}::{fd.name}" ent
            }
          }

def collectPhase1TemplateClass (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (tparams : List TemplateParam) (specArgs? : Option (List TemplateArg))
    (cd : ClassDecl) : MonoM Unit := do
  let st ← get
  let canon := manglePath (curNs ++ [cd.name])
  if let some rawSpecArgs := specArgs? then
    let some primCanon :=
      (if st.classTmpls.contains canon then some canon
       else lookupInNsTable st.nsClassTmpls curNs curUsings [cd.name] false)
      | throw s!"specialization of undeclared class template '{cd.name}'"
    let some td := st.classTmpls.get? primCanon
      | throw s!"internal error: missing primary class template '{primCanon}'"
    if tparams.isEmpty then
      let specDef : ClassSpecDef := {
        params := [], specArgs := rawSpecArgs, defNs := curNs, defUsings := curUsings, cd
      }
      let eqFn (es : ClassSpecDef) :=
        phase1ExplicitArgsMatch st es.defNs es.defUsings es.specArgs curNs curUsings rawSpecArgs
      let updatedSpecs :=
        if cd.isForwardDecl then
          if td.explicitSpecs.any eqFn then td.explicitSpecs else td.explicitSpecs ++ [specDef]
        else if td.explicitSpecs.any (fun es => es.cd.isForwardDecl && eqFn es) then
          Id.run do
            let mut replaced := false
            let mut out : List ClassSpecDef := []
            for es in td.explicitSpecs do
              if !replaced && es.cd.isForwardDecl && eqFn es then
                replaced := true
                out := out ++ [specDef]
              else
                out := out ++ [es]
            pure out
        else td.explicitSpecs ++ [specDef]
      modify fun s =>
        let td' := { td with explicitSpecs := updatedSpecs }
        { s with classTmpls := s.classTmpls.insert primCanon td' }
    else
      MonadExcept.ofExcept (validateTemplateParams cd.name tparams false false false)
      let specDef : ClassSpecDef := {
        params := tparams, specArgs := rawSpecArgs, defNs := curNs, defUsings := curUsings, cd
      }
      let eqFn (ps : ClassSpecDef) :=
        phase1PartialArgsMatch st ps.defNs ps.defUsings ps.params ps.specArgs
          curNs curUsings tparams rawSpecArgs
      let updatedSpecs :=
        if cd.isForwardDecl then
          if td.partialSpecs.any eqFn then td.partialSpecs else td.partialSpecs ++ [specDef]
        else if td.partialSpecs.any (fun ps => ps.cd.isForwardDecl && eqFn ps) then
          Id.run do
            let mut replaced := false
            let mut out : List ClassSpecDef := []
            for ps in td.partialSpecs do
              if !replaced && ps.cd.isForwardDecl && eqFn ps then
                replaced := true
                out := out ++ [specDef]
              else
                out := out ++ [ps]
            pure out
        else td.partialSpecs ++ [specDef]
      modify fun s =>
        let td' := { td with partialSpecs := updatedSpecs }
        { s with classTmpls := s.classTmpls.insert primCanon td' }
  else
    if tparams.isEmpty then
      throw s!"class template '{cd.name}' with empty 'template<>' requires specialization args"
    MonadExcept.ofExcept (validateTemplateParams cd.name tparams true true true)
    if let some prev := st.classTmpls.get? canon then
      if !prev.cd.isForwardDecl && !cd.isForwardDecl then
        throw s!"redefinition of class template '{canon}'"
      if cd.isForwardDecl then return ()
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

def collectPhase1TemplateFn (curNs : List String) (curUsings : ScopeUsings) (nsKey : String)
    (tparams : List TemplateParam) (specArgs? : Option (List TemplateArg))
    (fd : FnDecl) : MonoM Unit := do
  let st ← get
  if let some qc := fd.qualClass then
    let clsArgs := specArgs?.getD []
    let oolEntry : OutOfLineTmplMethod := {
      params := tparams, clsArgs, fd, defNs := curNs, defUsings := curUsings
    }
    attachOutOfLineToClass curNs curUsings qc tparams clsArgs
      (fun td => { td with oolMethods := td.oolMethods ++ [oolEntry] })
      (fun sp => { sp with oolMethods := sp.oolMethods ++ [oolEntry] })
  else if tparams.isEmpty then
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

end LeanQbe.T.Frontend.C0.Cpp
