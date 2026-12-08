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
  deriving Inhabited

/-- Deferred regular class-template method instantiated lazily on first call (or on
`template struct Foo<...>;`). -/
structure LazyMethodEntry where
  clsCanon : String
  clsDefNs : List String
  clsDefUsings : ScopeUsings
  clsLocalName : String
  clsIsUnion : Bool
  clsConstLocs : Std.HashMap String Int
  clsFields : List CppFieldDecl
  md : MethodDecl
  deriving Inhabited

structure MiniTypeEnv where
  locals : Std.HashMap String QualType := {}
  enclosingClass? : Option String := none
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

def wrapScopedBranchMono : CppStmt → CppStmt
  | .block ss => .block ss
  | .empty => .empty
  | single => .block [single]

def resolveClassNameCanon? (st : MonoState) (curNs : List String) (usings : ScopeUsings)
    (qt : QualType) : Option String :=
  match qt.stripRef.ty with
  | .structTag p isG | .unionTag p isG | .named p isG =>
    let k := manglePath p
    if st.concreteClasses.contains k || st.emittedClassDecls.contains k then some k
    else lookupInNsTable st.nsClasses curNs usings p isG
  | _ => none

def lookupClassDeclAny? (st : MonoState) (clsCanon : String) : Option ClassDecl :=
  (st.emittedClassDecls.get? clsCanon).orElse fun () => st.concreteClasses.get? clsCanon

def lookupClassMethodRetTy? (st : MonoState) (clsCanon : String) (meth : String) :
    Option QualType :=
  let fromConcrete := (lookupClassDeclAny? st clsCanon).bind fun cd =>
    (cd.methods.find? (·.name == meth)).map (·.retTy)
  fromConcrete.orElse fun () =>
    ((st.lazyClassMethods.getD clsCanon []).find? (·.md.name == meth)).map (·.md.retTy)

def inferMiniExprTy (st : MonoState) (curNs : List String) (usings : ScopeUsings)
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
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ | .sizeofPack _ =>
    some (QualType.plain CppType.u64)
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
    if !isG && fnPath.length == 1 then
      if let some locTy := mEnv.locals.get? fnPath.head! then
        (resolveClassNameCanon? st curNs usings locTy).bind fun clsCanon =>
          (lookupClassDeclAny? st clsCanon).bind fun cd =>
            ((cd.methods.find? (·.name == "__op_call")).map (·.retTy)).orElse fun () =>
              (cd.operators.find? (·.op == .call)).map (·.retTy)
      else if let some clsCanon := lookupInNsTable st.nsClasses curNs usings fnPath isG then
        let cNs := st.concreteClassNs.getD clsCanon []
        let rawNm := (lookupClassDeclAny? st clsCanon).map (·.name) |>.getD clsCanon
        let (fp, fg) := instFullPath cNs rawNm
        some (QualType.plain (.structTag fp fg))
      else
        let fnCanon? :=
          if st.concreteFns.contains fnPath.head! then some fnPath.head!
          else lookupInNsTable st.nsFns curNs usings fnPath isG
        fnCanon?.bind fun fc =>
          (st.concreteFns.get? fc).bind fun fds => fds.head?.map (·.retTy)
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
          let clsCanon? :=
            if st.emittedClassDecls.contains (manglePath clsPath) ||
                st.concreteClasses.contains (manglePath clsPath) then some (manglePath clsPath)
            else lookupInNsTable st.nsClasses curNs usings clsPath isG
          clsCanon?.bind fun cc => lookupClassMethodRetTy? st cc mNm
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
        (resolveClassNameCanon? st curNs usings ot).bind fun clsCanon =>
          lookupClassMethodRetTy? st clsCanon m
  | .arrowMethodCall ptr m _ =>
    (inferMiniExprTy st curNs usings mEnv ptr).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inner | .uniquePtr inner =>
        (resolveClassNameCanon? st curNs usings inner).bind fun clsCanon =>
          lookupClassMethodRetTy? st clsCanon m
      | _ => none
  | .callExpr callee _ =>
    (inferMiniExprTy st curNs usings mEnv callee).bind fun ct =>
      (resolveClassNameCanon? st curNs usings ct).bind fun clsCanon =>
        (lookupClassDeclAny? st clsCanon).bind fun cd =>
          ((cd.methods.find? (·.name == "__op_call")).map (·.retTy)).orElse fun () =>
            (cd.operators.find? (·.op == .call)).map (·.retTy)
  | _ => none

def applyAutoQual (autoPat : QualType) (inferred : QualType) : QualType :=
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

end LeanQbe.T.Frontend.C0.Cpp
