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
  concreteEnumPath : Std.HashMap String (List String × String) := {}
  classDefUsings : Std.HashMap String ScopeUsings := {}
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

def activeUsingsOf (nsUsings : Std.HashMap String ScopeUsings)
    (curNs : List String) : ScopeUsings :=
  (enclosingNsPrefixes curNs).reverse.foldl (fun acc p =>
    match nsUsings.get? (manglePath p) with
    | some u => acc.merge u
    | none => acc) {}

def activeUsingsAt (st : MonoState) (curNs : List String) : ScopeUsings :=
  activeUsingsOf st.nsUsings curNs

/-- Unqualified name lookup honoring ISO C++ per-scope precedence (`P1-14`):
1. Block-local `using` declarations (not inherited from `nsUsings`).
2. Each enclosing namespace `pfx` in `enclosingNsPrefixes curNs` (direct decl, then
   `nsUsings[pfx].symbolImports`).
3. `using namespace` directives (`usings.usingNamespaces`). -/
def lookupUnqualScoped {α : Type} (nsUsings : Std.HashMap String ScopeUsings)
    (curNs : List String) (usings : ScopeUsings) (nm : String)
    (probe : List String → Option α) : Option α := Id.run do
  if let some symP := usings.localSymbolImports.get? nm then
    if let some v := probe symP then return some v
  let nsActive := activeUsingsOf nsUsings curNs
  if let some symP := usings.symbolImports.get? nm then
    if nsActive.symbolImports.get? nm != some symP then
      if let some v := probe symP then return some v
  for pfx in enclosingNsPrefixes curNs do
    if let some v := probe (pfx ++ [nm]) then return some v
    if let some uPfx := nsUsings.get? (manglePath pfx) then
      if let some symP := uPfx.symbolImports.get? nm then
        if let some v := probe symP then return some v
  for uns in usings.usingNamespaces do
    if let some v := probe (uns ++ [nm]) then return some v
  return none

/-- Qualified multi-segment lookup (`head :: rest`) honoring per-scope `symbolImports` (`P1-14`). -/
def lookupQualScoped {α : Type} (nsUsings : Std.HashMap String ScopeUsings)
    (curNs : List String) (usings : ScopeUsings) (head : String) (rest : List String)
    (probe : List String → Option α) : Option α := Id.run do
  if let some symP := usings.localSymbolImports.get? head then
    if let some v := probe (symP ++ rest) then return some v
  let nsActive := activeUsingsOf nsUsings curNs
  if let some symP := usings.symbolImports.get? head then
    if nsActive.symbolImports.get? head != some symP then
      if let some v := probe (symP ++ rest) then return some v
  for pfx in enclosingNsPrefixes curNs do
    if let some v := probe (pfx ++ (head :: rest)) then return some v
    if let some uPfx := nsUsings.get? (manglePath pfx) then
      if let some symP := uPfx.symbolImports.get? head then
        if let some v := probe (symP ++ rest) then return some v
  for uns in usings.usingNamespaces do
    if let some v := probe (uns ++ (head :: rest)) then return some v
  return none

def lookupInNsTable {α : Type} (tbl : Std.HashMap String (Std.HashMap String α))
    (nsUsings : Std.HashMap String ScopeUsings) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isG : Bool) : Option α := Id.run do
  let direct (ns : List String) (nm : String) : Option α :=
    (tbl.get? (manglePath ns)).bind (·.get? nm)
  let probePath (fp : List String) : Option α :=
    match fp.reverse with
    | [] => none
    | last :: revInit => direct revInit.reverse last
  match path.reverse with
  | [] => return none
  | last :: revInit =>
    let nsRel := revInit.reverse
    if isG then
      return direct nsRel last
    if !nsRel.isEmpty then
      return (enclosingNsPrefixes curNs).findSome? fun pfx => direct (pfx ++ nsRel) last
    return lookupUnqualScoped nsUsings curNs usings last probePath

def wrapInNs (ns : List String) (d : CppDecl) : CppDecl :=
  if ns.isEmpty then d else .namespaceDecl ns [d]

def instFullPath (defNs : List String) (localName : String) : List String × Bool :=
  (defNs ++ [localName], true)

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
    | .enumDecl ed =>
      (ed.baseTy.any fun t => typeNeedsMono t.ty) ||
      ed.items.any (fun it => it.val.any exprNeedsMono)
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
    (selfClass? : Option (String × List String × Bool) := none)
    (constEnv : ConstEvalEnv := {}) : SubstEnv := Id.run do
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
    typeMap := tmap, valMap := vmap, typePackMap := tpmap, valPackMap := vpmap
    constEnv, selfClass?
  }

/-- Build a `SubstEnv` directly from `DeduceBindings` (used for class partial specializations). -/
def buildSubstEnvFromBinds (binds : DeduceBindings)
    (selfClass? : Option (String × List String × Bool) := none)
    (constEnv : ConstEvalEnv := {}) : SubstEnv :=
  {
    typeMap := binds.typeBinds
    valMap := binds.valBinds
    typePackMap := binds.typePackBinds
    valPackMap := binds.valPackBinds
    constEnv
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
          let aliasTgt? := (cd.typeAliases.find? (·.1 == subNm)).map (·.2) |>.orElse fun () =>
            cd.nestedDecls.findSome? fun
              | .typedefDecl anm aty => if anm == subNm then some aty else none
              | _ => none
          aliasTgt?.bind fun tgt =>
            let encU := st.classDefUsings.getD encCanon (activeUsingsAt st encNs)
            resolveClassNameCanon? st encNs encU tgt (some encCanon) (fuel - 1)
    match qt.stripRef.ty with
    | .structTag p isG | .unionTag p isG | .named p isG =>
      let localHit? : Option String :=
        if !isG && p.length == 1 then
          let nm := p.head!
          let aliasHit := (usings.typeAliases.get? nm).bind fun tgt =>
            if tgt.ty == qt.stripRef.ty then none
            else resolveClassNameCanon? st curNs usings tgt enclosingClass? (fuel - 1)
          aliasHit.orElse fun () => enclosingClass?.bind fun enc => checkNested enc nm
        else none
      localHit?.orElse fun () =>
        if let some c := lookupInNsTable st.nsClasses st.nsUsings curNs usings p isG then some c
        else if let some (aNs, tgt) :=
            lookupInNsTable st.nsAliases st.nsUsings curNs usings p isG then
          resolveClassNameCanon? st aNs (activeUsingsAt st aNs) tgt enclosingClass? (fuel - 1)
        else if p.length >= 2 then
          (List.range (p.length - 1)).reverse.findSome? fun idx =>
            let k := idx + 1
            let encQt := QualType.plain (.named (p.take k) isG)
            let encC? := resolveClassNameCanon? st curNs usings encQt enclosingClass? (fuel - 1)
            encC?.bind fun encC =>
              (p.drop k).foldlM (fun acc seg => checkNested acc seg) encC
        else if !isG && p.length == 1 then
          let k := p.head!
          if st.concreteClasses.contains k || st.emittedClassDecls.contains k then some k
          else none
        else none
    | _ => none

def lookupClassBaseCanon? (st : MonoState) (clsCanon : String) : Option String := do
  let cd ← lookupClassDeclAny? st clsCanon
  let (bIsG, bPath) ← cd.baseClass.orElse fun () =>
    cd.bases.head?.map fun b => (b.isGlobal, b.basePath)
  let cNs := st.concreteClassNs.getD clsCanon []
  let cU := st.classDefUsings.getD clsCanon (activeUsingsAt st cNs)
  let bc ← resolveClassNameCanon? st cNs cU (QualType.plain (.named bPath bIsG))
  if bc == clsCanon then none else some bc

partial def isClassDerivedFrom (st : MonoState) (subCanon baseCanon : String)
    (fuel : Nat := 16) : Bool :=
  if fuel == 0 || subCanon == baseCanon then false
  else match lookupClassBaseCanon? st subCanon with
    | some bc => bc == baseCanon || isClassDerivedFrom st bc baseCanon (fuel - 1)
    | none => false

def isQualTypeDerivedFrom (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (subQt baseQt : QualType) : Bool :=
  match resolveClassNameCanon? st curNs usings subQt,
        resolveClassNameCanon? st curNs usings baseQt with
  | some sc, some bc => isClassDerivedFrom st sc bc
  | _, _ => false

partial def lookupClassConstInHierarchy? (st : MonoState) (clsCanon nm : String)
    (fuel : Nat := 16) : Option QualType :=
  if fuel == 0 then none
  else match lookupClassDeclAny? st clsCanon with
    | some cd =>
      match cd.consts.find? (·.name == nm) with
      | some c => some c.ty
      | none =>
        (lookupClassBaseCanon? st clsCanon).bind fun bc =>
          lookupClassConstInHierarchy? st bc nm (fuel - 1)
    | none => none

def classDeclaresVirtualWith (cd : ClassDecl) (extraMethods : List MethodDecl := []) : Bool :=
  (cd.methods ++ extraMethods).any
    (fun m => m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual) ||
  (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal || d.isPureVirtual)
    |>.getD false)

def enumFullPath (st : MonoState) (enmCanon : String) : List String × Bool :=
  match st.concreteEnumPath.get? enmCanon with
  | some (eNs, rawNm) => instFullPath eNs rawNm
  | none => ([enmCanon], false)

private partial def resolveMemberTypePure? (st : MonoState) (clsCanon : String)
    (tail : List String) (outerConst : Bool) (fuel : Nat) : Option QualType :=
  if fuel == 0 then none
  else match tail with
  | [] => none
  | seg :: more =>
    let rec findInCls (cc : String) (hf : Nat) : Option QualType :=
      if hf == 0 then none
      else match lookupClassDeclAny? st cc with
      | none => none
      | some cd =>
        let cNs := st.concreteClassNs.getD cc []
        let cU := st.classDefUsings.getD cc (activeUsingsAt st cNs)
        let aliasHit? := (cd.typeAliases.find? (·.1 == seg)).map (·.2) |>.orElse fun () =>
          cd.nestedDecls.findSome? fun
            | .typedefDecl anm aty => if anm == seg then some aty else none
            | _ => none
        if let some tgt := aliasHit? then
          let rTgt := resolveTypeInMonoPure st cNs cU tgt (fuel - 1)
          if more.isEmpty then some (composeQual outerConst rTgt)
          else (resolveClassNameCanon? st cNs cU rTgt (some cc)).bind fun nextC =>
            resolveMemberTypePure? st nextC more outerConst (fuel - 1)
        else
          let subCanon := manglePath (cNs ++ [cd.name, seg])
          if st.concreteClasses.contains subCanon || st.emittedClassDecls.contains subCanon then
            if more.isEmpty then
              let isU := (lookupClassDeclAny? st subCanon).map (·.isUnion) |>.getD false
              let (fp, fg) := instFullPath (cNs ++ [cd.name]) seg
              let tag := if isU then CppType.unionTag fp fg else CppType.structTag fp fg
              some { ty := tag, isConst := outerConst }
            else
              resolveMemberTypePure? st subCanon more outerConst (fuel - 1)
          else if more.isEmpty then
            if st.constEnv.enumBases.contains subCanon then
              let (ep, eg) := enumFullPath st subCanon
              some { ty := .enumTag ep eg, isConst := outerConst }
            else
              (lookupClassBaseCanon? st cc).bind fun bc => findInCls bc (hf - 1)
          else
            (lookupClassBaseCanon? st cc).bind fun bc => findInCls bc (hf - 1)
    findInCls clsCanon 16
where
  /-- Pure scope-aware type resolver for `ConstEvalScope`, overload ranking, and deduction. -/
  resolveTypeInMonoPure (st : MonoState) (curNs : List String) (usings : ScopeUsings)
      (qt : QualType) (fuel : Nat := 16) : QualType :=
    if fuel == 0 then qt
    else
      let go (t : QualType) := resolveTypeInMonoPure st curNs usings t (fuel - 1)
      match qt.ty with
      | .ptr e => { qt with ty := .ptr (go e) }
      | .ref e => mkRefCollapsed false (go e)
      | .rvalRef e => mkRefCollapsed true (go e)
      | .array e l => { qt with ty := .array (go e) l }
      | .optional e => { qt with ty := .optional (go e) }
      | .expected o er => { qt with ty := .expected (go o) (go er) }
      | .span e => { qt with ty := .span (go e) }
      | .uniquePtr e => { qt with ty := .uniquePtr (go e) }
      | .boringArray e => { qt with ty := .boringArray (go e) }
      | .inplaceVector e c => { qt with ty := .inplaceVector (go e) c }
      | .tuple ts => { qt with ty := .tuple (ts.map go) }
      | .fnPtr ret ps => { qt with ty := .fnPtr (go ret) (ps.map go) }
      | .named path isG =>
        if !isG && path.length == 1 then
          if let some tgt := usings.typeAliases.get? path.head! then
            if tgt.ty != qt.ty then
              composeQual qt.isConst (resolveTypeInMonoPure st curNs usings tgt (fuel - 1))
            else qt
          else if let some (aNs, tgt) :=
              lookupInNsTable st.nsAliases st.nsUsings curNs usings path false then
            composeQual qt.isConst
              (resolveTypeInMonoPure st aNs (activeUsingsAt st aNs) tgt (fuel - 1))
          else if let some clsC :=
              lookupInNsTable st.nsClasses st.nsUsings curNs usings path false then
            let cNs := st.concreteClassNs.getD clsC []
            let cd? := lookupClassDeclAny? st clsC
            let rawNm := cd?.map (·.name) |>.getD clsC
            let isU := cd?.map (·.isUnion) |>.getD false
            let (fp, fg) := instFullPath cNs rawNm
            { ty := if isU then .unionTag fp fg else .structTag fp fg, isConst := qt.isConst }
          else if let some enmC :=
              lookupInNsTable st.nsEnums st.nsUsings curNs usings path false then
            let (ep, eg) := enumFullPath st enmC
            { ty := .enumTag ep eg, isConst := qt.isConst }
          else qt
        else if let some (aNs, tgt) :=
            lookupInNsTable st.nsAliases st.nsUsings curNs usings path isG then
          composeQual qt.isConst
            (resolveTypeInMonoPure st aNs (activeUsingsAt st aNs) tgt (fuel - 1))
        else if let some clsC :=
            lookupInNsTable st.nsClasses st.nsUsings curNs usings path isG then
          let cNs := st.concreteClassNs.getD clsC []
          let cd? := lookupClassDeclAny? st clsC
          let rawNm := cd?.map (·.name) |>.getD clsC
          let isU := cd?.map (·.isUnion) |>.getD false
          let (fp, fg) := instFullPath cNs rawNm
          { ty := if isU then .unionTag fp fg else .structTag fp fg, isConst := qt.isConst }
        else if let some enmC :=
            lookupInNsTable st.nsEnums st.nsUsings curNs usings path isG then
          let (ep, eg) := enumFullPath st enmC
          { ty := .enumTag ep eg, isConst := qt.isConst }
        else if path.length >= 2 then
          let hit? := (List.range (path.length - 1)).reverse.findSome? fun idx =>
            let k := idx + 1
            let pfx := path.take k
            let tail := path.drop k
            let pfxQt := QualType.plain (.named pfx isG)
            (resolveClassNameCanon? st curNs usings pfxQt).bind fun cc =>
              resolveMemberTypePure? st cc tail qt.isConst (fuel - 1)
          hit?.getD qt
        else qt
      | .structTag path isG =>
        if let some clsC := lookupInNsTable st.nsClasses st.nsUsings curNs usings path isG then
          let cNs := st.concreteClassNs.getD clsC []
          let rawNm := (lookupClassDeclAny? st clsC).map (·.name) |>.getD clsC
          let (fp, fg) := instFullPath cNs rawNm
          { ty := .structTag fp fg, isConst := qt.isConst }
        else qt
      | .unionTag path isG =>
        if let some clsC := lookupInNsTable st.nsClasses st.nsUsings curNs usings path isG then
          let cNs := st.concreteClassNs.getD clsC []
          let rawNm := (lookupClassDeclAny? st clsC).map (·.name) |>.getD clsC
          let (fp, fg) := instFullPath cNs rawNm
          { ty := .unionTag fp fg, isConst := qt.isConst }
        else qt
      | .enumTag path isG =>
        if let some enmC := lookupInNsTable st.nsEnums st.nsUsings curNs usings path isG then
          let (ep, eg) := enumFullPath st enmC
          { ty := .enumTag ep eg, isConst := qt.isConst }
        else qt
      | _ => qt

/-- Exported pure scope-aware type resolver for `ConstEvalScope`, ranking, and deduction. -/
def resolveTypeInMono (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qt : QualType) (fuel : Nat := 16) : QualType :=
  resolveMemberTypePure?.resolveTypeInMonoPure st curNs usings qt fuel

private def directConstExact? (ce : ConstEvalEnv) (fp : List String) :
    Option (Option QualType × Int) :=
  let j := String.intercalate "::" fp
  let m := manglePath fp
  let val? := (ce.consts.get? j).orElse fun () =>
    (ce.consts.get? m).orElse fun () =>
      match fp with | [s] => ce.consts.get? s | _ => none
  val?.map fun v =>
    let ty? := (ce.constTys.get? j).orElse fun () =>
      (ce.constTys.get? m).orElse fun () =>
        match fp with | [s] => ce.constTys.get? s | _ => none
    (ty?, v)

private def directConstTyExact? (ce : ConstEvalEnv) (fp : List String) : Option QualType :=
  let j := String.intercalate "::" fp
  let m := manglePath fp
  (ce.constTys.get? j).orElse fun () =>
    (ce.constTys.get? m).orElse fun () =>
      match fp with | [s] => ce.constTys.get? s | _ => none

private partial def lookupClassConstValInHierarchy? (st : MonoState) (clsCanon item : String)
    (fuel : Nat := 16) : Option (Option QualType × Int) :=
  if fuel == 0 then none
  else
    let cNs := st.concreteClassNs.getD clsCanon []
    let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
    let hit? := (directConstExact? st.constEnv (cNs ++ [rawNm, item])).orElse fun () =>
      (directConstExact? st.constEnv [clsCanon, item])
    hit?.orElse fun () =>
      (lookupClassBaseCanon? st clsCanon).bind fun bc =>
        lookupClassConstValInHierarchy? st bc item (fuel - 1)

private def lookupEnumBaseScoped? (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isG : Bool := false) : Option QualType :=
  let scopedHit := (lookupInNsTable st.nsEnums st.nsUsings curNs usings path isG).bind fun ec =>
    st.constEnv.enumBases.get? ec
  scopedHit.orElse fun () =>
    if isG || path.length == 1 then
      (st.constEnv.enumBases.get? (String.intercalate "::" path)).orElse fun () =>
        st.constEnv.enumBases.get? (manglePath path)
    else none

private def isScopedEnumScoped? (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isG : Bool := false) : Bool :=
  match lookupInNsTable st.nsEnums st.nsUsings curNs usings path isG with
  | some ec => st.constEnv.scopedEnums.contains ec
  | none =>
    if isG || path.length == 1 then
      st.constEnv.scopedEnums.contains (String.intercalate "::" path) ||
      st.constEnv.scopedEnums.contains (manglePath path)
    else false

private def directFnExact? (ce : ConstEvalEnv) (fp : List String) : Option ConstEvalFn :=
  let j := String.intercalate "::" fp
  let m := manglePath fp
  (ce.fns.get? j).orElse fun () => ce.fns.get? m

private def directFnsExact (ce : ConstEvalEnv) (fp : List String) : List ConstEvalFn :=
  let j := String.intercalate "::" fp
  let m := manglePath fp
  match ce.fnOverloads.get? j with
  | some xs => xs
  | none =>
    match ce.fnOverloads.get? m with
    | some xs => xs
    | none =>
      match directFnExact? ce fp with
      | some f => [f]
      | none => []

/-- Build a strictly namespace- and `using`-scoped `ConstEvalScope` for `MonoTemplates`. -/
def MonoState.toConstEvalScope (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) : ConstEvalScope :=
  let effScope (fnNs? : Option (List String)) : List String × ScopeUsings :=
    match fnNs? with
    | some fns => (fns, activeUsingsAt st fns)
    | none => (curNs, usings)
  let tryCanonAgg (c : String) : Option C0Type :=
    if st.constEnv.layoutEnv.structs.contains c then some (.structRef c)
    else if st.constEnv.layoutEnv.unions.contains c then some (.unionRef c)
    else none
  let resolveAggAt (fnNs? : Option (List String)) (p : List String) (g : Bool) : Option C0Type :=
    let (ns, u) := effScope fnNs?
    (resolveClassNameCanon? st ns u (QualType.plain (.named p g))).bind tryCanonAgg
      |>.orElse fun () => if !g && p.length == 1 then tryCanonAgg p.head! else none
  {
    layoutEnv := st.constEnv.layoutEnv
    realFnPtr := st.constEnv.realFnPtr
    resolveAlias := fun qt => resolveTypeInMono st curNs usings qt
    lookupEnumBase := fun p => lookupEnumBaseScoped? st curNs usings p false
    resolveAggRef? := fun p => resolveAggAt none p false
    resolveAliasIn? := some fun fnNs? qt =>
      let (ns, u) := effScope fnNs?
      resolveTypeInMono st ns u qt
    lookupEnumBaseIn? := some fun fnNs? p g =>
      let (ns, u) := effScope fnNs?
      lookupEnumBaseScoped? st ns u p g
    resolveAggRefIn? := some resolveAggAt
    isScopedEnum := fun p => isScopedEnumScoped? st curNs usings p false
    isScopedEnumIn? := some fun fnNs? p g =>
      let (ns, u) := effScope fnNs?
      isScopedEnumScoped? st ns u p g
    resolveType := fun fnNs? qt =>
      let (ns, u) := effScope fnNs?
      pure (resolveTypeInMono st ns u qt)
    lookupConst := fun fnNs? path isG _ => do
      let (ns, u) := effScope fnNs?
      let lookupQualAgg (clsPath : List String) (item : String) (g : Bool) :
          Option (Option QualType × Int) :=
        let clsHit := (resolveClassNameCanon? st ns u (QualType.plain (.named clsPath g))).bind
          fun cc => lookupClassConstValInHierarchy? st cc item
        clsHit.orElse fun () =>
          (lookupInNsTable st.nsEnums st.nsUsings ns u clsPath g).bind fun ec =>
            let (ep, _) := enumFullPath st ec
            directConstExact? st.constEnv (ep ++ [item])
              |>.orElse fun () => directConstExact? st.constEnv [ec, item]
      if isG then
        let hit := (directConstExact? st.constEnv path).orElse fun () =>
          if path.length >= 2 then lookupQualAgg path.dropLast path.getLast! true else none
        return hit
      match path with
      | [] => return none
      | [nm] =>
        return lookupUnqualScoped st.nsUsings ns u nm (directConstExact? st.constEnv)
      | head :: rest =>
        if let some hit := lookupQualScoped st.nsUsings ns u head rest
            (directConstExact? st.constEnv) then
          return some hit
        if let some hit := lookupQualAgg path.dropLast path.getLast! false then return some hit
        -- Already-mangled canonical class path emitted by `prepareConstExpr`
        let pfxM := manglePath path.dropLast
        if st.emittedClassDecls.contains pfxM || st.concreteClasses.contains pfxM then
          return lookupClassConstValInHierarchy? st pfxM path.getLast!
        return none
    lookupSizeofSym? := fun fnNs? path isG =>
      let (ns, u) := effScope fnNs?
      (lookupInNsTable st.nsConstVars st.nsUsings ns u path isG).orElse fun () =>
        if isG then directConstTyExact? st.constEnv path
        else match path with
          | [] => none
          | [nm] => lookupUnqualScoped st.nsUsings ns u nm (directConstTyExact? st.constEnv)
          | head :: rest =>
            lookupQualScoped st.nsUsings ns u head rest (directConstTyExact? st.constEnv)
    lookupFn := fun fnNs? path isG =>
      let (ns, u) := effScope fnNs?
      if isG then
        (directFnExact? st.constEnv path).orElse fun () =>
          if path.length >= 2 then
            (resolveClassNameCanon? st ns u (QualType.plain (.named path.dropLast true))).bind
              fun cc => directFnExact? st.constEnv [cc, path.getLast!]
          else none
      else match path with
        | [] => none
        | [nm] => lookupUnqualScoped st.nsUsings ns u nm (directFnExact? st.constEnv)
        | head :: rest =>
          (lookupQualScoped st.nsUsings ns u head rest (directFnExact? st.constEnv)).orElse
            fun () =>
              (resolveClassNameCanon? st ns u (QualType.plain (.named path.dropLast false))).bind
                fun cc => directFnExact? st.constEnv [cc, path.getLast!]
    lookupFns? := some fun fnNs? path isG =>
      let (ns, u) := effScope fnNs?
      let nonEmpty (xs : List ConstEvalFn) : Option (List ConstEvalFn) :=
        if xs.isEmpty then none else some xs
      let probeFns (fp : List String) : Option (List ConstEvalFn) :=
        nonEmpty (directFnsExact st.constEnv fp)
      if isG then
        (probeFns path).orElse (fun () =>
          if path.length >= 2 then
            (resolveClassNameCanon? st ns u (QualType.plain (.named path.dropLast true))).bind
              fun cc => probeFns [cc, path.getLast!]
          else none) |>.getD []
      else match path with
        | [] => []
        | [nm] => (lookupUnqualScoped st.nsUsings ns u nm probeFns).getD []
        | head :: rest =>
          ((lookupQualScoped st.nsUsings ns u head rest probeFns).orElse fun () =>
            (resolveClassNameCanon? st ns u (QualType.plain (.named path.dropLast false))).bind
              fun cc => probeFns [cc, path.getLast!]).getD []
  }

private partial def collectFlattenedBaseFields (st : MonoState) (clsCanon : String)
    (fuel : Nat := 16) : Option (List CppFieldDecl × Bool) :=
  if fuel == 0 then none
  else match lookupClassDeclAny? st clsCanon with
  | none => none
  | some cd =>
    let ownPoly := classDeclaresVirtualWith cd
    if cd.inheritBaseCtors.isEmpty || cd.fields.isEmpty then
      some (cd.fields, ownPoly)
    else match lookupClassBaseCanon? st clsCanon with
      | none => some (cd.fields, ownPoly)
      | some bc =>
        (collectFlattenedBaseFields st bc (fuel - 1)).map fun (bFlds, bPoly) =>
          (bFlds ++ cd.fields, bPoly || ownPoly)

/-- Compute and register SysV LP64 class layout matching both `Cxx17Sugar.expandSingleInheritance`
(field flattening when `!cd.fields.isEmpty && !cd.inheritBaseCtors.isEmpty`) and
`Obj/Hierarchy.buildClassHierarchies` (`__base` / `u32 __vtag` layout). Refuses to register a bogus
partial layout if base layout is missing. -/
def MonoState.registerClassLayoutInMono (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) (canonName : String) (cd : ClassDecl)
    (extraMethods : List MethodDecl := []) : MonoState :=
  if cd.isForwardDecl || cd.bases.length > 1 || cd.baseTemplateArgs.isSome then st
  else
    let sc := st.toConstEvalScope curNs usings
    let bSpec? := cd.baseClass.orElse fun () =>
      cd.bases.head?.map fun b => (b.isGlobal, b.basePath)
    let layoutInputs? : Option (List FieldDecl × List CppFieldDecl) :=
      match bSpec? with
      | none =>
        let isPoly := classDeclaresVirtualWith cd extraMethods
        let hdr := if isPoly then [{ name := some "__vtag", ty := .u32 }] else []
        some (hdr, cd.fields)
      | some (bIsG, bPath) =>
        match resolveClassNameCanon? st curNs usings (QualType.plain (.named bPath bIsG)) with
        | none => none
        | some bCanon =>
          if bCanon == canonName || !st.constEnv.layoutEnv.structs.contains bCanon then none
          else if cd.inheritBaseCtors.isEmpty || cd.fields.isEmpty then
            some ([{ name := some "__base", ty := .structRef bCanon }], cd.fields)
          else
            match collectFlattenedBaseFields st bCanon with
            | none => none
            | some (bFlds, bPoly) =>
              let isPoly := bPoly || classDeclaresVirtualWith cd extraMethods
              let hdr := if isPoly then [{ name := some "__vtag", ty := .u32 }] else []
              some (hdr, bFlds ++ cd.fields)
    match layoutInputs? with
    | none => st
    | some (hdr, flds) =>
      let ce' := st.constEnv.registerClassLayoutWith canonName cd.isUnion hdr flds
        sc.resolveAlias sc.lookupEnumBase sc.resolveAggRef?
        (some (sc.lookupEnumBaseAt none)) (some (sc.resolveAggRefAt none))
      { st with constEnv := ce' }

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

/-- Non-dominated Pareto frontier of conversion rank vectors among concrete non-template
functions `cands` for `argTys`. -/
def concreteFnRankFrontier (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (cands : List FnDecl) (argTys : List (Option QualType))
    (argLVals : List Bool) : List (List ConvRank) := Id.run do
  let sc := st.toConstEvalScope curNs usings
  let isDeriv := isQualTypeDerivedFrom st curNs usings
  let mut ranks : List (List ConvRank) := []
  for fd in cands do
    if let some r := rankInstantiatedFnParams sc.resolveAlias sc.lookupEnumBase isDeriv
        fd.params argTys argLVals sc.isScopedEnum then
      ranks := ranks ++ [r]
  return paretoFrontierRanks ranks

/-- Non-dominated Pareto frontier of conversion rank vectors among concrete/lazy non-template
methods named `meth` on `clsCanon` (and its base classes) for `argTys`. -/
partial def concreteMethodRankFrontier (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) (clsCanon meth : String) (recvIsConst : Option Bool)
    (argTys : List (Option QualType)) (argLVals : List Bool)
    (fuel : Nat := 16) : List (List ConvRank) :=
  if fuel == 0 then []
  else
    let sc := st.toConstEvalScope curNs usings
    let isDeriv := isQualTypeDerivedFrom st curNs usings
    let concreteMs := (lookupClassDeclAny? st clsCanon).map (·.methods) |>.getD []
    let lazyMs := (st.lazyClassMethods.getD clsCanon []).map (·.md)
    let allMs := (concreteMs ++ lazyMs).filter (·.name == meth)
    let ranksHere := Id.run do
      let mut ranks : List (List ConvRank) := []
      for m in allMs do
        let constOk := match recvIsConst with
          | some true => m.isConst || m.isStatic
          | _ => true
        if constOk then
          if let some r := rankInstantiatedFnParams sc.resolveAlias sc.lookupEnumBase isDeriv
              m.params argTys argLVals sc.isScopedEnum then
            ranks := ranks ++ [r]
      return paretoFrontierRanks ranks
    if !ranksHere.isEmpty then ranksHere
    else match lookupClassBaseCanon? st clsCanon with
      | some bc =>
        concreteMethodRankFrontier st curNs usings bc meth recvIsConst argTys argLVals (fuel - 1)
      | none => []

private def unwrapMiniEnum (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qt : QualType) : QualType :=
  let rqt := resolveTypeInMono st curNs usings qt.stripRef
  match rqt.ty with
  | .enumTag p isG | .named p isG =>
    if isScopedEnumScoped? st curNs usings p isG then rqt
    else match lookupEnumBaseScoped? st curNs usings p isG with
      | some bty => resolveTypeInMono st curNs usings bty
      | none => rqt
  | _ => rqt

private def intPromoteMiniTy (ty : CppType) : CppType :=
  match ty with
  | .bool => CppType.i32
  | .int _ w => if w < 32 then CppType.i32 else ty
  | other => other

private def isArithMiniTy : CppType → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

private def usualArithMiniTy (t1 t2 : CppType) : Option CppType :=
  if !isArithMiniTy t1 || !isArithMiniTy t2 then none
  else if t1 == .f64 || t2 == .f64 then some .f64
  else
    let p1 := intPromoteMiniTy t1
    let p2 := intPromoteMiniTy t2
    match p1, p2 with
    | .int s1 w1, .int s2 w2 =>
      let (cs, cw) := usualArithSignedBits s1 w1 s2 w2
      some (.int cs cw)
    | _, _ => some p1

private def binOpToOverloadOp? : BinOp → Option OverloadOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .div => some .div | .mod => some .mod | .bitand => some .bitand
  | .bitor => some .bitor | .bitxor => some .bitxor
  | .shl => some .shl | .shr => some .shr
  | .eq => some .eq | .ne => some .ne | .lt => some .lt
  | .le => some .le | .gt => some .gt | .ge => some .ge
  | _ => none

private def lookupQualVarMini (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isG : Bool) : Option QualType :=
  let sc := st.toConstEvalScope curNs usings
  (sc.lookupSizeofSym? none path isG).orElse fun () =>
    if path.length >= 2 then
      let clsPath := path.dropLast
      let item := path.getLast!
      (resolveClassNameCanon? st curNs usings (QualType.plain (.named clsPath isG))).bind
        fun clsCanon => lookupClassConstInHierarchy? st clsCanon item
    else none

/-- Resolve `operator->` chain (up to 8 steps, matching ISO C++ `[over.ref]`) for mini type
inference (`C0PP-M4c`). -/
private partial def resolveMiniArrowInner? (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) (encCls? : Option String) (qt : QualType)
    (fuel : Nat := 8) : Option QualType :=
  if fuel == 0 then none
  else match qt.stripRef.ty with
    | .ptr inner | .uniquePtr inner => some inner
    | _ =>
      (resolveClassNameCanon? st curNs usings qt encCls?).bind fun clsCanon =>
        let ret? := (lookupClassMethodRetTy? st clsCanon "__op_arrow").orElse fun () =>
          lookupClassOperatorRetTy? st clsCanon .arrow
        ret?.bind fun rty => resolveMiniArrowInner? st curNs usings encCls? rty (fuel - 1)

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
      let fromCls := mEnv.enclosingClass?.bind fun clsCanon =>
        let fldHit :=
          if mEnv.locals.contains "this" then
            (lookupClassFieldInHierarchy? st clsCanon nm).map fun fty =>
              let thisConst := (mEnv.locals.get? "this").map (fun t =>
                match t.ty with | .ptr inn => inn.isConst | _ => false) |>.getD false
              { fty with isConst := thisConst || fty.isConst }
          else none
        fldHit.orElse fun () => lookupClassConstInHierarchy? st clsCanon nm
      fromCls.orElse fun () =>
        (st.toConstEvalScope curNs usings).lookupSizeofSym? none [nm] false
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
  | .unary op sub =>
    (inferMiniExprTy st curNs usings mEnv sub).map fun qt =>
      let u := unwrapMiniEnum st curNs usings qt
      match op with
      | .neg | .pos | .bitnot =>
        if u.ty == .f64 then QualType.plain .f64
        else if isArithMiniTy u.ty then QualType.plain (intPromoteMiniTy u.ty)
        else qt
      | _ => qt
  | .binary op l r =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => some (QualType.plain .bool)
    | .shl | .shr =>
      (inferMiniExprTy st curNs usings mEnv l).map fun lt =>
        let lu := unwrapMiniEnum st curNs usings lt
        if isArithMiniTy lu.ty then QualType.plain (intPromoteMiniTy lu.ty) else lt
    | _ =>
      let lt? := inferMiniExprTy st curNs usings mEnv l
      let rt? := inferMiniExprTy st curNs usings mEnv r
      match lt?, rt? with
      | some lt, some rt =>
        let lVal := resolveTypeInMono st curNs usings lt.stripRef
        let rVal := resolveTypeInMono st curNs usings rt.stripRef
        let opRet? := (resolveClassNameCanon? st curNs usings lVal mEnv.enclosingClass?).bind
          fun cc => (binOpToOverloadOp? op).bind (lookupClassOperatorRetTy? st cc)
        opRet?.orElse fun () =>
          let lu := unwrapMiniEnum st curNs usings lVal
          let ru := unwrapMiniEnum st curNs usings rVal
          match op, lu.ty, ru.ty with
          | .add, .ptr _, _ => some (QualType.plain lu.ty)
          | .add, _, .ptr _ => some (QualType.plain ru.ty)
          | .sub, .ptr _, .ptr _ => some (QualType.plain CppType.i64)
          | .sub, .ptr _, _ => some (QualType.plain lu.ty)
          | _, _, _ =>
            (usualArithMiniTy lu.ty ru.ty).map QualType.plain |>.orElse fun () => some lt
      | some lt, none => some lt
      | none, some rt => some rt
      | none, none => none
  | .ternary _ t f =>
    let tt? := inferMiniExprTy st curNs usings mEnv t
    let ft? := inferMiniExprTy st curNs usings mEnv f
    match tt?, ft? with
    | some tt, some ft =>
      let tVal := resolveTypeInMono st curNs usings tt.stripRef
      let fVal := resolveTypeInMono st curNs usings ft.stripRef
      if canonQualEq { tVal with isConst := false } { fVal with isConst := false } &&
          (tVal.ty matches .enumTag _ _) then
        some (QualType.plain tVal.ty)
      else
        let tu := unwrapMiniEnum st curNs usings tVal
        let fu := unwrapMiniEnum st curNs usings fVal
        if isArithMiniTy tu.ty && isArithMiniTy fu.ty then
          (usualArithMiniTy tu.ty fu.ty).map QualType.plain
        else match tVal.ty, fVal.ty with
          | .nullptrTy, .ptr _ => some (QualType.plain fVal.ty)
          | .ptr _, .nullptrTy => some (QualType.plain tVal.ty)
          | .ptr p1, .ptr p2 =>
            let mc := p1.isConst || p2.isConst
            if p1.ty == .void || p2.ty == .void then
              some (QualType.plain (.ptr { ty := .void, isConst := mc }))
            else if canonQualEq { p1 with isConst := false } { p2 with isConst := false } then
              some (QualType.plain (.ptr { p1 with isConst := mc }))
            else if isQualTypeDerivedFrom st curNs usings p1 p2 then
              some (QualType.plain (.ptr { p2 with isConst := mc }))
            else if isQualTypeDerivedFrom st curNs usings p2 p1 then
              some (QualType.plain (.ptr { p1 with isConst := mc }))
            else some tt
          | _, _ => some tt
    | some tt, none => some tt
    | none, some ft => some ft
    | none, none => none
  | .field base fld =>
    (inferMiniExprTy st curNs usings mEnv base).bind fun bt =>
      (resolveClassNameCanon? st curNs usings bt mEnv.enclosingClass?).bind fun clsCanon =>
        (lookupClassFieldInHierarchy? st clsCanon fld).map fun fty =>
          { fty with isConst := bt.stripRef.isConst || fty.isConst }
  | .arrow ptr fld =>
    (inferMiniExprTy st curNs usings mEnv ptr).bind fun pt =>
      (resolveMiniArrowInner? st curNs usings mEnv.enclosingClass? pt).bind fun inner =>
        (resolveClassNameCanon? st curNs usings inner mEnv.enclosingClass?).bind fun clsCanon =>
          (lookupClassFieldInHierarchy? st clsCanon fld).map fun fty =>
            { fty with isConst := inner.isConst || fty.isConst }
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
  | .call fnPath isG args =>
    let pickConcreteRetTy (fc : String) : Option QualType :=
      match st.concreteFns.get? fc with
      | none | some [] => none
      | some [fd] => some fd.retTy
      | some fds =>
        let aTys := args.map (inferMiniExprTy st curNs usings mEnv)
        let sc := st.toConstEvalScope curNs usings
        let isDeriv := isQualTypeDerivedFrom st curNs usings
        let aLVs := args.map fun | .var _ | .unary .deref _ | .arrow _ _ | .index _ _ => true
                                 | _ => false
        let ranked := fds.filterMap fun fd =>
          (rankInstantiatedFnParams sc.resolveAlias sc.lookupEnumBase isDeriv
            fd.params aTys aLVs sc.isScopedEnum).map fun r => (fd, r)
        let best := ranked.filter fun (_, rA) =>
          !ranked.any fun (_, rB) => isBetterRankList rB rA
        match best with
        | [(w, _)] => some w.retTy
        | _ => fds.head?.map (·.retTy)
    if !isG && fnPath.length == 1 then
      let nm := fnPath.head!
      if let some locTy := mEnv.locals.get? nm then
        let rLoc := resolveTypeInMono st curNs usings locTy.stripRef
        match rLoc.ty with
        | .fnPtr ret _ => some ret
        | _ =>
          (resolveClassNameCanon? st curNs usings rLoc mEnv.enclosingClass?).bind fun clsCanon =>
            (lookupClassMethodRetTy? st clsCanon "__op_call").orElse fun () =>
              lookupClassOperatorRetTy? st clsCanon .call
      else
        let fromEnc := mEnv.enclosingClass?.bind fun encC =>
          lookupClassMethodRetTy? st encC nm
        fromEnc.orElse fun () =>
          if let some clsCanon :=
              lookupInNsTable st.nsClasses st.nsUsings curNs usings fnPath false then
            let cNs := st.concreteClassNs.getD clsCanon []
            let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
            let (fp, fg) := instFullPath cNs rawNm
            some (QualType.plain (.structTag fp fg))
          else
            let fnCanon? :=
              (lookupInNsTable st.nsFns st.nsUsings curNs usings fnPath false).orElse fun () =>
                if st.concreteFns.contains nm then some nm else none
            fnCanon?.bind pickConcreteRetTy
    else if let some clsCanon :=
        lookupInNsTable st.nsClasses st.nsUsings curNs usings fnPath isG then
      let cNs := st.concreteClassNs.getD clsCanon []
      let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
      let (fp, fg) := instFullPath cNs rawNm
      some (QualType.plain (.structTag fp fg))
    else
      let fromFn :=
        (lookupInNsTable st.nsFns st.nsUsings curNs usings fnPath isG).bind pickConcreteRetTy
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
      (resolveMiniArrowInner? st curNs usings mEnv.enclosingClass? pt).bind fun inner =>
        (resolveClassNameCanon? st curNs usings inner mEnv.enclosingClass?).bind fun clsCanon =>
          lookupClassMethodRetTy? st clsCanon m
  | .callExpr callee _ =>
    (inferMiniExprTy st curNs usings mEnv callee).bind fun ct =>
      let rct := resolveTypeInMono st curNs usings ct.stripRef
      match rct.ty with
      | .fnPtr ret _ => some ret
      | _ =>
        (resolveClassNameCanon? st curNs usings rct mEnv.enclosingClass?).bind fun clsCanon =>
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
      else if let some (aNs, tgt) :=
          lookupInNsTable st.nsAliases st.nsUsings curNs usings [nm] false then
        qualifyPatternQualType st aNs (activeUsingsAt st aNs) tparamNames
          (composeQual qt.isConst tgt) (fuel - 1)
      else if let some clsC :=
          lookupInNsTable st.nsClasses st.nsUsings curNs usings [nm] false then
        let cNs := st.concreteClassNs.getD clsC []
        let cd? := lookupClassDeclAny? st clsC
        let rawNm := cd?.map (·.name) |>.getD clsC
        let isU := cd?.map (·.isUnion) |>.getD false
        let (fp, fg) := instFullPath cNs rawNm
        { qt with ty := if isU then .unionTag fp fg else .structTag fp fg }
      else if let some enmC :=
          lookupInNsTable st.nsEnums st.nsUsings curNs usings [nm] false then
        let (ep, eg) := enumFullPath st enmC
        { qt with ty := .enumTag ep eg }
      else qt
    | .named p isG =>
      if let some (aNs, tgt) :=
          lookupInNsTable st.nsAliases st.nsUsings curNs usings p isG then
        qualifyPatternQualType st aNs (activeUsingsAt st aNs) tparamNames
          (composeQual qt.isConst tgt) (fuel - 1)
      else if let some clsC :=
          lookupInNsTable st.nsClasses st.nsUsings curNs usings p isG then
        let cNs := st.concreteClassNs.getD clsC []
        let cd? := lookupClassDeclAny? st clsC
        let rawNm := cd?.map (·.name) |>.getD clsC
        let isU := cd?.map (·.isUnion) |>.getD false
        let (fp, fg) := instFullPath cNs rawNm
        { qt with ty := if isU then .unionTag fp fg else .structTag fp fg }
      else if let some enmC :=
          lookupInNsTable st.nsEnums st.nsUsings curNs usings p isG then
        let (ep, eg) := enumFullPath st enmC
        { qt with ty := .enumTag ep eg }
      else if p.length >= 2 then
        let hit? := (List.range (p.length - 1)).reverse.findSome? fun idx =>
          let k := idx + 1
          let pfx := p.take k
          let tail := p.drop k
          if !isG && pfx.length == 1 && tparamNames.contains pfx.head! then none
          else (resolveClassNameCanon? st curNs usings (QualType.plain (.named pfx isG))).bind
            fun cc => resolveMemberTypePure? st cc tail qt.isConst (fuel - 1)
        hit?.getD qt
      else qt
    | .templateApp p isG args tail =>
      let args' := args.map qualTArg
      if let some clsC :=
          lookupInNsTable st.nsClassTmpls st.nsUsings curNs usings p isG then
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
  let some aliasCanon := lookupInNsTable st.nsAliasTmpls st.nsUsings defNs defUsings tpath isG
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

private partial def hasNonStaticClassMethod? (st : MonoState) (clsCanon meth : String)
    (fuel : Nat := 16) : Bool :=
  if fuel == 0 then false
  else
    let fromConcrete := (lookupClassDeclAny? st clsCanon).any fun cd =>
      cd.methods.any (fun m => m.name == meth && !m.isStatic)
    let fromLazy := (st.lazyClassMethods.getD clsCanon []).any fun e =>
      e.md.name == meth && !e.md.isStatic
    let fromTmpl := (st.classTmplMethods.getD clsCanon []).any fun e =>
      e.md.name == meth && !e.md.isStatic
    if fromConcrete || fromLazy || fromTmpl then true
    else match lookupClassBaseCanon? st clsCanon with
      | some bc => hasNonStaticClassMethod? st bc meth (fuel - 1)
      | none => false

private def checkFreeIdentMini (st : MonoState) (mEnv : MiniTypeEnv)
    (bound : Std.HashSet String) (nm : String) (isCallCallee : Bool)
    (acc : List String × Bool) : List String × Bool :=
  if bound.contains nm then acc
  else if mEnv.locals.contains nm && nm != "this" then
    (if acc.1.contains nm then acc.1 else acc.1 ++ [nm], acc.2)
  else if !mEnv.locals.contains "this" then acc
  else match mEnv.enclosingClass? with
    | some clsCanon =>
      let isFld := (lookupClassFieldInHierarchy? st clsCanon nm).isSome
      let isMeth := isCallCallee && hasNonStaticClassMethod? st clsCanon nm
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
    | .templateCall [nm] false targs [] args =>
      let a1 := checkFreeIdentMini st mEnv b nm true a
      AstMap.foldExprChildren (scanFreeExpr st mEnv b) a1
        (.templateCall [nm] false targs [] args)
    | .lambda innerDefCap innerCaps innerPs _ _ innerBody =>
      let a1 := innerCaps.foldl (fun acc c => match c with
        | .byVal nm | .byRef nm => checkFreeIdentMini st mEnv b nm false acc
        | .thisCap => (acc.1, true)
        | .initVal _ ie | .initRef _ ie => scanFreeExpr st mEnv b acc ie) a
      let a2 := innerPs.foldl (fun acc p => match p.defaultVal with
        | some de => scanFreeExpr st mEnv b acc de
        | none => acc) a1
      if innerDefCap == .none then a2
      else
        let b1 := innerPs.foldl (fun bnd p => match p.name with
          | some nm => bnd.insert nm | none => bnd) b
        let b2 := innerCaps.foldl (fun bnd c => match c with
          | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => bnd.insert nm
          | .thisCap => bnd) b1
        (scanFreeStmtList st mEnv b2 a2 innerBody).1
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
  private partial def collectFreeOuterExpr (outerCaps : Std.HashSet String)
      (b : Std.HashSet String) (acc : List String) (e : CppExpr) : List String :=
    match e with
    | .var nm =>
      if !b.contains nm && outerCaps.contains nm && !acc.contains nm then acc ++ [nm] else acc
    | .call [nm] false args =>
      let a1 :=
        if !b.contains nm && outerCaps.contains nm && !acc.contains nm then acc ++ [nm] else acc
      args.foldl (collectFreeOuterExpr outerCaps b) a1
    | .lambda subDefCap subCaps subPs _ _ subBody =>
      let a1 := subCaps.foldl (fun a c => match c with
        | .byVal nm | .byRef nm =>
          if !b.contains nm && outerCaps.contains nm && !a.contains nm then a ++ [nm] else a
        | .initVal _ ie | .initRef _ ie => collectFreeOuterExpr outerCaps b a ie
        | .thisCap => a) acc
      let a2 := subPs.foldl (fun a p => match p.defaultVal with
        | some de => collectFreeOuterExpr outerCaps b a de
        | none => a) a1
      if subDefCap == .none then a2
      else
        let sb1 := subPs.foldl (fun bnd p => match p.name with
          | some nm => bnd.insert nm | none => bnd) b
        let sb2 := subCaps.foldl (fun bnd c => match c with
          | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => bnd.insert nm
          | .thisCap => bnd) sb1
        (collectFreeOuterStmtList outerCaps sb2 a2 subBody).1
    | _ => AstMap.foldExprChildren (collectFreeOuterExpr outerCaps b) acc e

  private partial def collectFreeOuterLVal (outerCaps : Std.HashSet String)
      (b : Std.HashSet String) (acc : List String) (lv : CppLVal) : List String :=
    match lv with
    | .var nm =>
      if !b.contains nm && outerCaps.contains nm && !acc.contains nm then acc ++ [nm] else acc
    | .dot sub _ => collectFreeOuterLVal outerCaps b acc sub
    | _ => AstMap.foldLValExprs (collectFreeOuterExpr outerCaps b) acc lv

  private partial def collectFreeOuterStmt (outerCaps : Std.HashSet String)
      (b : Std.HashSet String) (acc : List String) (s : CppStmt) :
      List String × Std.HashSet String :=
    let a0 := match s with
      | .callStmt _ [nm] false _ =>
        if !b.contains nm && outerCaps.contains nm && !acc.contains nm then acc ++ [nm] else acc
      | _ => acc
    AstMap.foldStmtScoped (collectFreeOuterExpr outerCaps) (collectFreeOuterLVal outerCaps)
      (collectFreeOuterStmt outerCaps) (collectFreeOuterStmtList outerCaps) b a0 s

  private partial def collectFreeOuterStmtList (outerCaps : Std.HashSet String)
      (b : Std.HashSet String) (acc : List String) (stmts : List CppStmt) :
      List String × Std.HashSet String :=
    stmts.foldl (fun (a, bnd) st1 => collectFreeOuterStmt outerCaps bnd a st1) (acc, b)
end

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
          if (lookupClassMethodRetTy? st clsC nm).isSome ||
             !(lookupClassTmplMethodsInHierarchy st clsC nm).isEmpty then
            .arrowMethodCall (.arrow .thisExpr "__cap_this") nm args'
          else if (lookupClassFieldInHierarchy? st clsC nm).isSome then
            .callExpr (.arrow (.arrow .thisExpr "__cap_this") nm) args'
          else .call [nm] false args'
        | none => .call [nm] false args'
      else .call [nm] false args'
    | .templateCall path isG targs tail args =>
      let targs' := targs.map fun
        | .exprArg ex => .exprArg (rwCapExpr st mEnv valCaps refCaps hasThis b ex)
        | .packExpandExpr ex => .packExpandExpr (rwCapExpr st mEnv valCaps refCaps hasThis b ex)
        | other => other
      let args' := args.map (rwCapExpr st mEnv valCaps refCaps hasThis b)
      match path, isG, tail with
      | [nm], false, [] =>
        if !b.contains nm && hasThis then
          match mEnv.enclosingClass? with
          | some clsC =>
            if !(lookupClassTmplMethodsInHierarchy st clsC nm).isEmpty then
              .methodTemplateCall (.arrow .thisExpr "__cap_this") true nm targs' args'
            else .templateCall path isG targs' tail args'
          | none => .templateCall path isG targs' tail args'
        else .templateCall path isG targs' tail args'
      | _, _, _ => .templateCall path isG targs' tail args'
    | .lambda innerDefCap innerCaps innerPs innerRt? innerMut innerBody =>
      let caps' := innerCaps.map fun
        | .byVal nm =>
          if !b.contains nm && (valCaps.contains nm || refCaps.contains nm) then
            .initVal nm (rwCapExpr st mEnv valCaps refCaps hasThis b (.var nm))
          else .byVal nm
        | .byRef nm =>
          if !b.contains nm && (valCaps.contains nm || refCaps.contains nm) then
            .initRef nm (rwCapExpr st mEnv valCaps refCaps hasThis b (.var nm))
          else .byRef nm
        | .initVal nm ie => .initVal nm (rwCapExpr st mEnv valCaps refCaps hasThis b ie)
        | .initRef nm ie => .initRef nm (rwCapExpr st mEnv valCaps refCaps hasThis b ie)
        | .thisCap => .thisCap
      let ps' := innerPs.map fun p =>
        { p with defaultVal := p.defaultVal.map (rwCapExpr st mEnv valCaps refCaps hasThis b) }
      let b1 := innerPs.foldl (fun bnd p => match p.name with
        | some nm => bnd.insert nm | none => bnd) b
      let b2 := innerCaps.foldl (fun bnd c => match c with
        | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => bnd.insert nm
        | .thisCap => bnd) b1
      let innerHasThis := hasThis && (innerDefCap != .none || innerCaps.any (· == .thisCap))
      let (caps'', b3) :=
        if innerDefCap == .none then (caps', b2)
        else
          let outerCapSet := valCaps.fold (fun s k => s.insert k) refCaps
          let extraNms := (collectFreeOuterStmtList outerCapSet b2 [] innerBody).1
          let synCaps := extraNms.map fun nm =>
            let outerAccess := rwCapExpr st mEnv valCaps refCaps hasThis b (.var nm)
            if innerDefCap == .byVal then .initVal nm outerAccess
            else .initRef nm outerAccess
          let b' := extraNms.foldl (fun bnd nm => bnd.insert nm) b2
          (caps' ++ synCaps, b')
      let body' := (rwCapStmtList st mEnv {} {} innerHasThis b3 innerBody).1
      .lambda innerDefCap caps'' ps' innerRt? innerMut body'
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
        | none => { env with locals := env.locals.erase nm }
      ([], env')
    | .structBindDecl _ _ vars _ =>
      let locs' := vars.foldl (fun m v => if v.isDiscard then m else m.erase v.name) env.locals
      ([], { env with locals := locs' })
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
    | .rangeFor _ _ _ b => ((collectMiniRetStmt st curNs usings env b).1, env)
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

private def unifyMiniPairTy (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (t1 t2 : QualType) : Except String QualType := do
  let v1 := resolveTypeInMono st curNs usings { t1.stripRef with isConst := false }
  let v2 := resolveTypeInMono st curNs usings { t2.stripRef with isConst := false }
  if canonQualEq v1 v2 then
    return v1
  let u1 := unwrapMiniEnum st curNs usings v1
  let u2 := unwrapMiniEnum st curNs usings v2
  if isArithMiniTy u1.ty && isArithMiniTy u2.ty then
    if let some ut := usualArithMiniTy u1.ty u2.ty then
      return QualType.plain ut
  match v1.ty, v2.ty with
  | .nullptrTy, .ptr _ => return v2
  | .ptr _, .nullptrTy => return v1
  | .ptr p1, .ptr p2 =>
    let mc := p1.isConst || p2.isConst
    if canonQualEq { p1 with isConst := false } { p2 with isConst := false } then
      return QualType.plain (.ptr { p1 with isConst := mc })
    if isQualTypeDerivedFrom st curNs usings p1 p2 then
      return QualType.plain (.ptr { p2 with isConst := mc })
    if isQualTypeDerivedFrom st curNs usings p2 p1 then
      return QualType.plain (.ptr { p1 with isConst := mc })
  | _, _ => pure ()
  throw s!"conflicting deduced return types in lambda: '{repr t1}' vs '{repr t2}'"

private def deduceMiniLambdaRetTy (st : MonoState) (curNs : List String)
    (usings : ScopeUsings) (mEnv : MiniTypeEnv) (body : List CppStmt) :
    Except String QualType := do
  let rets := collectMiniReturnTys st curNs usings mEnv body
  match rets with
  | [] => pure (QualType.plain .void)
  | r0 :: rest =>
    match r0 with
    | none =>
      if rest.any (·.isSome) then
        throw "conflicting deduced return types in lambda ('void' vs non-void value)"
      pure (QualType.plain .void)
    | some t0 =>
      let mut acc := t0
      for r in rest do
        match r with
        | none =>
          throw "conflicting deduced return types in lambda (non-void value vs 'void')"
        | some ti =>
          acc ← unifyMiniPairTy st curNs usings acc ti
      pure acc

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
  if hasThisCap then
    if let some thisPtrTy := mEnv.locals.get? "this" then
      bLocals := bLocals.insert "this" thisPtrTy
  for p in namedPs do
    if let some pnm := p.name then bLocals := bLocals.insert pnm p.ty
  let bodyMini : MiniTypeEnv := {
    locals := bLocals
    enclosingClass? := mEnv.enclosingClass?
  }
  let retTy : QualType ← match rt? with
    | some rt => pure rt
    | none => MonadExcept.ofExcept (deduceMiniLambdaRetTy st0 curNs usings bodyMini body)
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
  modify fun s =>
    let s1 : MonoState := {
      s with
      nextLambdaId := seqId + 1
      nsClasses := insertNsMap s.nsClasses (manglePath curNs) rawClsNm canonClsNm
      concreteClasses := s.concreteClasses.insert canonClsNm finalCd
      concreteClassNs := s.concreteClassNs.insert canonClsNm curNs
      classDefUsings := s.classDefUsings.insert canonClsNm usings
      mangleReg := s.mangleReg.recordUserName canonClsNm
      pendingClasses := s.pendingClasses ++ [(curNs, .classDecl finalCd)]
    }
    s1.registerClassLayoutInMono curNs usings canonClsNm finalCd
  pure (.ctorCall (QualType.plain (.structTag fp fg)) ctorCallArgs)

def desugarLambdaArgs (curNs : List String) (usings : ScopeUsings) (mEnv : MiniTypeEnv)
    (args : List CppExpr) : MonoM (List CppExpr) :=
  args.mapM (desugarLambdaArgInMono curNs usings mEnv)

end LeanQbe.T.Frontend.C0.Cpp
