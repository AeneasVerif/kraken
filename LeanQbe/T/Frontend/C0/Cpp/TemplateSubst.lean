/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import Std.Data.HashMap

/-!
# Capture-Avoiding Template Substitution (`TemplateSubst`)

Pure (non-`meta`) AST substitution engine for C++0 template instantiation:
* Exact ISO C++ `const` composition (`const T` with `T = u32*` -> `u32* const`) and
  reference collapsing (`[dcl.ref]/6`: `(X&)& -> X&`, `(X&)&& -> X&`, `(X&&)& -> X&`,
  `(X&&)&& -> X&&`).
* Lexical shadowing protection for local variables, parameters, `for`-init/`rangeFor`
  bindings, `using` type aliases, nested structs, and inner member-template parameters.
* Injected-class-name rewriting (`Foo` inside `template<...> struct Foo`) and dependent
  member lookup (`typename T::value_type`, `T::CAP`, `T::make(...)`).
* Fail-closed NTTP immutability & non-addressability (`N = 5`, `N++`, `&N` rejected loudly).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Substitution environment binding type parameters, NTTPs, and optional injected class name. -/
structure SubstEnv : Type where
  typeMap : Std.HashMap String QualType := {}
  valMap : Std.HashMap String (QualType × Int) := {}
  /-- `(rawTemplateName, instPath, isUnion)` when substituting inside a class template body. -/
  selfClass? : Option (String × List String × Bool) := none
  deriving Inhabited

def SubstEnv.shadowVal (env : SubstEnv) (nm : String) : SubstEnv :=
  { env with valMap := env.valMap.erase nm }

def SubstEnv.shadowType (env : SubstEnv) (nm : String) : SubstEnv :=
  { env with typeMap := env.typeMap.erase nm }

def SubstEnv.shadowParams (env : SubstEnv) (ps : List ParamDecl) : SubstEnv :=
  ps.foldl (fun acc p => match p.name with | some nm => acc.shadowVal nm | none => acc) env

def SubstEnv.shadowTemplateParams (env : SubstEnv) (tps : List TemplateParam) : SubstEnv :=
  tps.foldl (fun acc tp =>
    match tp with
    | .typeParam nm _ => acc.shadowType nm
    | .nonTypeParam _ nm _ => acc.shadowVal nm) env

/-- Exact ISO C++ `const` composition: `const` does not apply to outer references. -/
def composeQual (outerConst : Bool) (inner : QualType) : QualType :=
  if inner.isAnyRef then inner
  else { inner with isConst := outerConst || inner.isConst }

/-- ISO C++ `[dcl.ref]/6` reference collapsing. -/
def mkRefCollapsed (isRVal : Bool) (inner : QualType) : QualType :=
  match inner.ty with
  | .ref _ => inner
  | .rvalRef e => if isRVal then inner else QualType.plain (.ref e)
  | _ => QualType.plain (if isRVal then .rvalRef inner else .ref inner)

private def selfClassTag (instPath : List String) (isUnion : Bool) : CppType :=
  let isG := instPath.length > 1
  if isUnion then .unionTag instPath isG else .structTag instPath isG

private def isEnvSelfName (env : SubstEnv) (nm : String) : Option (List String × Bool) :=
  match env.selfClass? with
  | some (rawNm, instPath, isUnion) => if nm == rawNm then some (instPath, isUnion) else none
  | none => none

mutual
  /-- Capture-avoiding substitution into a `QualType`. -/
  partial def substQualType (env : SubstEnv) (qt : QualType) : Except String QualType := do
    match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .auto | .nullptrTy => pure qt
    | .ptr e =>
      pure { ty := .ptr (← substQualType env e), isConst := qt.isConst }
    | .ref e =>
      pure (mkRefCollapsed false (← substQualType env e))
    | .rvalRef e =>
      pure (mkRefCollapsed true (← substQualType env e))
    | .array e len? =>
      pure { ty := .array (← substQualType env e) len?, isConst := qt.isConst }
    | .arrayExpr e lenE =>
      pure {
        ty := .arrayExpr (← substQualType env e) (← substExpr env lenE), isConst := qt.isConst
      }
    | .tuple ts =>
      pure { ty := .tuple (← ts.mapM (substQualType env)), isConst := qt.isConst }
    | .optional e =>
      pure { ty := .optional (← substQualType env e), isConst := qt.isConst }
    | .expected ok err =>
      pure {
        ty := .expected (← substQualType env ok) (← substQualType env err), isConst := qt.isConst
      }
    | .span e =>
      pure { ty := .span (← substQualType env e), isConst := qt.isConst }
    | .uniquePtr e =>
      pure { ty := .uniquePtr (← substQualType env e), isConst := qt.isConst }
    | .boringArray e =>
      pure { ty := .boringArray (← substQualType env e), isConst := qt.isConst }
    | .inplaceVector e cap =>
      pure { ty := .inplaceVector (← substQualType env e) cap, isConst := qt.isConst }
    | .inplaceVectorExpr e capE =>
      pure {
        ty := .inplaceVectorExpr (← substQualType env e) (← substExpr env capE)
        isConst := qt.isConst
      }
    | .anonAggregate isU flds =>
      let flds' ← flds.mapM (substFieldDecl env)
      pure { ty := .anonAggregate isU flds', isConst := qt.isConst }
    | .named path isG =>
      if !isG then
        match path with
        | [nm] =>
          if let some sub := env.typeMap.get? nm then
            return composeQual qt.isConst sub
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return { ty := selfClassTag instPath isUnion, isConst := qt.isConst }
          pure qt
        | head :: rest =>
          if let some sub := env.typeMap.get? head then
            match sub.ty with
            | .structTag p g | .named p g | .unionTag p g | .enumTag p g =>
              return { ty := .named (p ++ rest) g, isConst := qt.isConst }
            | .templateApp tp tg targs ttail =>
              return { ty := .templateApp tp tg targs (ttail ++ rest), isConst := qt.isConst }
            | other =>
              throw (s!"cannot access nested type '::{String.intercalate "::" rest}' " ++
                s!"on non-class type {repr other}")
          if let some (instPath, _) := isEnvSelfName env head then
            return { ty := .named (instPath ++ rest) (instPath.length > 1), isConst := qt.isConst }
          pure qt
        | [] => pure qt
      else pure qt
    | .structTag path isG =>
      if !isG then
        match path with
        | [nm] =>
          if let some sub := env.typeMap.get? nm then
            return composeQual qt.isConst sub
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return { ty := selfClassTag instPath isUnion, isConst := qt.isConst }
          pure qt
        | _ => pure qt
      else pure qt
    | .unionTag path isG =>
      if !isG then
        match path with
        | [nm] =>
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return { ty := selfClassTag instPath isUnion, isConst := qt.isConst }
          pure qt
        | _ => pure qt
      else pure qt
    | .enumTag _ _ => pure qt
    | .templateApp path isG args tail =>
      let args' ← args.mapM (substTemplateArg env)
      pure { ty := .templateApp path isG args' tail, isConst := qt.isConst }

  partial def substTemplateArg (env : SubstEnv) (arg : TemplateArg) :
      Except String TemplateArg := do
    match arg with
    | .typeArg ty => pure (.typeArg (← substQualType env ty))
    | .exprArg e => pure (.exprArg (← substExpr env e))

  partial def substFieldDecl (env : SubstEnv) (f : CppFieldDecl) : Except String CppFieldDecl := do
    let ty' ← substQualType env f.ty
    let bwE'? ← f.bitWidthExpr.mapM (substExpr env)
    pure { f with ty := ty', bitWidthExpr := bwE'? }

  /-- Capture-avoiding substitution into a `CppExpr` (enforcing NTTP non-addressability). -/
  partial def substExpr (env : SubstEnv) (e : CppExpr) : Except String CppExpr := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .thisExpr => pure e
    | .var nm =>
      if let some (cty, val) := env.valMap.get? nm then
        pure (mkConstLiteralExpr {} cty val)
      else pure e
    | .qualVar path isG =>
      if !isG then
        match path with
        | head :: rest =>
          if !rest.isEmpty then
            if let some sub := env.typeMap.get? head then
              match sub.ty with
              | .structTag p g | .named p g | .unionTag p g | .enumTag p g =>
                return .qualVar (p ++ rest) g
              | .templateApp tp tg targs ttail =>
                return .templateQualVar tp tg targs (ttail ++ rest)
              | other =>
                throw (s!"cannot access member '::{String.intercalate "::" rest}' " ++
                  s!"on non-class type {repr other}")
            if let some (instPath, _) := isEnvSelfName env head then
              return .qualVar (instPath ++ rest) (instPath.length > 1)
          pure e
        | [] => pure e
      else pure e
    | .cast ty s => pure (.cast (← substQualType env ty) (← substExpr env s))
    | .staticCast ty s => pure (.staticCast (← substQualType env ty) (← substExpr env s))
    | .reinterpretCast ty s => pure (.reinterpretCast (← substQualType env ty) (← substExpr env s))
    | .sizeofTy ty => pure (.sizeofTy (← substQualType env ty))
    | .sizeofExpr s => pure (.sizeofExpr (← substExpr env s))
    | .alignofTy ty => pure (.alignofTy (← substQualType env ty))
    | .offsetof ty fld => pure (.offsetof (← substQualType env ty) fld)
    | .unary .addrOf (.var nm) =>
      if env.valMap.contains nm then
        throw s!"cannot take address of non-type template parameter '{nm}'"
      pure e
    | .unary op s => pure (.unary op (← substExpr env s))
    | .binary op l r => pure (.binary op (← substExpr env l) (← substExpr env r))
    | .ternary c t f => pure (.ternary (← substExpr env c) (← substExpr env t) (← substExpr env f))
    | .field b fld => pure (.field (← substExpr env b) fld)
    | .arrow p fld => pure (.arrow (← substExpr env p) fld)
    | .index a i => pure (.index (← substExpr env a) (← substExpr env i))
    | .call path isG args =>
      let args' ← args.mapM (substExpr env)
      if !isG then
        match path with
        | [nm] =>
          if let some sub := env.typeMap.get? nm then
            return .ctorCall sub args'
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return .ctorCall (QualType.plain (selfClassTag instPath isUnion)) args'
          pure (.call path false args')
        | head :: rest =>
          if let some sub := env.typeMap.get? head then
            match sub.ty with
            | .structTag p g | .named p g | .unionTag p g =>
              return .call (p ++ rest) g args'
            | .templateApp tp tg targs ttail =>
              return .templateCall tp tg targs (ttail ++ rest) args'
            | other =>
              let mStr := String.intercalate "::" rest
              throw s!"cannot call '::{mStr}' on non-class type {repr other}"
          if let some (instPath, _) := isEnvSelfName env head then
            return .call (instPath ++ rest) (instPath.length > 1) args'
          pure (.call path false args')
        | [] => pure (.call path false args')
      else pure (.call path true args')
    | .callExpr callee args =>
      pure (.callExpr (← substExpr env callee) (← args.mapM (substExpr env)))
    | .methodCall o m args =>
      pure (.methodCall (← substExpr env o) m (← args.mapM (substExpr env)))
    | .arrowMethodCall p m args =>
      pure (.arrowMethodCall (← substExpr env p) m (← args.mapM (substExpr env)))
    | .ctorCall ty args =>
      pure (.ctorCall (← substQualType env ty) (← args.mapM (substExpr env)))
    | .stdMove s => pure (.stdMove (← substExpr env s))
    | .stdCall fn tys args =>
      pure (.stdCall fn (← tys.mapM (substQualType env)) (← args.mapM (substExpr env)))
    | .optSome ty? v =>
      pure (.optSome (← ty?.mapM (substQualType env)) (← substExpr env v))
    | .optNone ty? => pure (.optNone (← ty?.mapM (substQualType env)))
    | .expOk o? er? v? =>
      pure (.expOk (← o?.mapM (substQualType env)) (← er?.mapM (substQualType env))
        (← v?.mapM (substExpr env)))
    | .expErr o? er? v =>
      pure (.expErr (← o?.mapM (substQualType env)) (← er?.mapM (substQualType env))
        (← substExpr env v))
    | .spanMake ty? p l =>
      pure (.spanMake (← ty?.mapM (substQualType env)) (← substExpr env p) (← substExpr env l))
    | .tupleLit es => pure (.tupleLit (← es.mapM (substExpr env)))
    | .templateCall path isG targs tail args =>
      let targs' ← targs.mapM (substTemplateArg env)
      let args' ← args.mapM (substExpr env)
      pure (.templateCall path isG targs' tail args')
    | .templateQualVar path isG targs tail =>
      let targs' ← targs.mapM (substTemplateArg env)
      pure (.templateQualVar path isG targs' tail)
    | .methodTemplateCall obj isArrow meth targs args =>
      let obj' ← substExpr env obj
      let targs' ← targs.mapM (substTemplateArg env)
      let args' ← args.mapM (substExpr env)
      pure (.methodTemplateCall obj' isArrow meth targs' args')

  /-- Capture-avoiding substitution into a `CppLVal` (rejects modifying NTTPs). -/
  partial def substLVal (env : SubstEnv) (lv : CppLVal) : Except String CppLVal := do
    match lv with
    | .var nm =>
      if env.valMap.contains nm then
        throw s!"cannot modify non-type template parameter '{nm}'"
      pure (.var nm)
    | .deref p => pure (.deref (← substExpr env p))
    | .arrow p fld => pure (.arrow (← substExpr env p) fld)
    | .index a i => pure (.index (← substExpr env a) (← substExpr env i))
    | .dot b fld => pure (.dot (← substLVal env b) fld)
    | .exprDot b fld => pure (.exprDot (← substExpr env b) fld)
end

private def substUsingDecl (env : SubstEnv) (u : UsingDecl) :
    Except String (UsingDecl × SubstEnv) := do
  match u with
  | .typeAlias alias tgt =>
    let tgt' ← substQualType env tgt
    pure (.typeAlias alias tgt', env.shadowType alias)
  | other => pure (other, env)

mutual
  /-- Capture-avoiding substitution through a lexical statement sequence, tracking shadowing. -/
  partial def substStmtList (env : SubstEnv) (stmts : List CppStmt) :
      Except String (List CppStmt × SubstEnv) := do
    let mut cur := env
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next) ← substStmt cur s
      cur := next
      out := out ++ [s']
    pure (out, cur)

  /-- Capture-avoiding substitution into a single `CppStmt`. -/
  partial def substStmt (env : SubstEnv) (s : CppStmt) : Except String (CppStmt × SubstEnv) := do
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ => pure (s, env)
    | .block ss =>
      let (ss', _) ← substStmtList env ss
      pure (.block ss', env)
    | .decl ty nm init =>
      let ty' ← substQualType env ty
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← substExpr env e))
        | .ctorArgs es => pure (CppInitVal.ctorArgs (← es.mapM (substExpr env)))
      pure (.decl ty' nm init', env.shadowVal nm)
    | .autoDecl ty nm init =>
      let ty' ← substQualType env ty
      let init' ← substExpr env init
      pure (.autoDecl ty' nm init', env.shadowVal nm)
    | .structBindDecl isC isR vars init =>
      let init' ← substExpr env init
      let env' := vars.foldl (fun acc v => if v.isDiscard then acc else acc.shadowVal v.name) env
      pure (.structBindDecl isC isR vars init', env')
    | .ctorDecl ty nm args =>
      let ty' ← substQualType env ty
      let args' ← args.mapM (substExpr env)
      pure (.ctorDecl ty' nm args', env.shadowVal nm)
    | .assign lv op? rhs =>
      pure (.assign (← substLVal env lv) op? (← substExpr env rhs), env)
    | .incDec lv isInc =>
      pure (.incDec (← substLVal env lv) isInc, env)
    | .exprStmt e => pure (.exprStmt (← substExpr env e), env)
    | .callStmt tgts fn isG args =>
      let mut cur := env
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .decl ty nm =>
          tgts' := tgts' ++ [.decl (← substQualType cur ty) nm]
          cur := cur.shadowVal nm
        | .lval lv => tgts' := tgts' ++ [.lval (← substLVal cur lv)]
        | .discard => tgts' := tgts' ++ [.discard]
      let args' ← args.mapM (substExpr env)
      pure (.callStmt tgts' fn isG args', cur)
    | .ifStmt c t e? =>
      let c' ← substExpr env c
      let (t', _) ← substStmt env t
      let e'? ← match e? with
        | some els => let (ep, _) ← substStmt env els; pure (some ep)
        | none => pure none
      pure (.ifStmt c' t' e'?, env)
    | .ifConstexprStmt c t e? =>
      let c' ← substExpr env c
      let (t', _) ← substStmt env t
      let e'? ← match e? with
        | some els => let (ep, _) ← substStmt env els; pure (some ep)
        | none => pure none
      pure (.ifConstexprStmt c' t' e'?, env)
    | .whileStmt c b =>
      let c' ← substExpr env c
      let (b', _) ← substStmt env b
      pure (.whileStmt c' b', env)
    | .doWhileStmt b c =>
      let (b', _) ← substStmt env b
      let c' ← substExpr env c
      pure (.doWhileStmt b' c', env)
    | .forStmt i? c? st? b =>
      let (i'?, forEnv) ← match i? with
        | some (.block ss) =>
          let (ss', e1) ← substStmtList env ss
          pure (some (.block ss'), e1)
        | some initS =>
          let (ip, e1) ← substStmt env initS
          pure (some ip, e1)
        | none => pure (none, env)
      let c'? ← c?.mapM (substExpr forEnv)
      let st'? ← match st? with
        | some stS => let (sp, _) ← substStmt forEnv stS; pure (some sp)
        | none => pure none
      let (b', _) ← substStmt forEnv b
      pure (.forStmt i'? c'? st'? b', env)
    | .rangeFor ty v r b =>
      let ty' ← substQualType env ty
      let r' ← substExpr env r
      let (b', _) ← substStmt (env.shadowVal v) b
      pure (.rangeFor ty' v r' b', env)
    | .switchStmt sc arms =>
      let sc' ← substExpr env sc
      let arms' ← arms.mapM fun a => do
        let vs' ← a.vals.mapM (substExpr env)
        let (bd', _) ← substStmtList env a.body
        pure { a with vals := vs', body := bd' }
      pure (.switchStmt sc' arms', env)
    | .retStmt vs => pure (.retStmt (← vs.mapM (substExpr env)), env)
    | .labelStmt lbl inner =>
      let (inner', next) ← substStmt env inner
      pure (.labelStmt lbl inner', next)
    | .assumeStmt c => pure (.assumeStmt (← substExpr env c), env)
    | .checkStmt c ln => pure (.checkStmt (← substExpr env c) ln, env)
    | .assertStmt c ln => pure (.assertStmt (← substExpr env c) ln, env)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (← substExpr env c) msg, env)
    | .tryStmt ty nm e =>
      let ty' ← substQualType env ty
      let e' ← substExpr env e
      pure (.tryStmt ty' nm e', env.shadowVal nm)
    | .tryVoidStmt e => pure (.tryVoidStmt (← substExpr env e), env)
    | .usingStmt u =>
      let (u', next) ← substUsingDecl env u
      pure (.usingStmt u', next)
end

/-- Substitute into a parameter list, shadowing earlier parameter names in later defaults. -/
def substParamList (env : SubstEnv) (params : List ParamDecl) :
    Except String (List ParamDecl × SubstEnv) := do
  let mut cur := env
  let mut out : List ParamDecl := []
  for p in params do
    let ty' ← substQualType env p.ty
    let def'? ← p.defaultVal.mapM (substExpr cur)
    out := out ++ [{ p with ty := ty', defaultVal := def'? }]
    if let some nm := p.name then
      cur := cur.shadowVal nm
  pure (out, cur)

/-- Substitute into a `MethodDecl`. -/
def substMethodDecl (env : SubstEnv) (md : MethodDecl) : Except String MethodDecl := do
  let retTy' ← substQualType env md.retTy
  let (params', bodyEnv) ← substParamList env md.params
  let body'? ← md.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { md with retTy := retTy', params := params', body := body'? }

/-- Substitute into a `CtorDecl` (rewriting `className` to `instLocalName`). -/
def substCtorDecl (env : SubstEnv) (instLocalName : String) (c : CtorDecl) :
    Except String CtorDecl := do
  let (params', bodyEnv) ← substParamList env c.params
  let inits' ← c.inits.mapM fun mi => do
    pure { mi with args := ← mi.args.mapM (substExpr bodyEnv) }
  let body'? ← c.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { c with className := instLocalName, params := params', inits := inits', body := body'? }

/-- Substitute into a `DtorDecl` (rewriting `className` to `instLocalName`). -/
def substDtorDecl (env : SubstEnv) (instLocalName : String) (d : DtorDecl) :
    Except String DtorDecl := do
  let body'? ← d.body.mapM fun ss => do
    let (ss', _) ← substStmtList env ss
    pure ss'
  pure { d with className := instLocalName, body := body'? }

/-- Substitute into an `AssignOpDecl` (rewriting `className` to `instLocalName`). -/
def substAssignOpDecl (env : SubstEnv) (instLocalName : String) (a : AssignOpDecl) :
    Except String AssignOpDecl := do
  let retTy' ← substQualType env a.retTy
  let ([p'], bodyEnv) ← substParamList env [a.param]
    | throw "internal error: unexpected assignOp param list"
  let body'? ← a.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { a with className := instLocalName, retTy := retTy', param := p', body := body'? }

/-- Substitute into an `OperatorDecl`. -/
def substOperatorDecl (env : SubstEnv) (od : OperatorDecl) : Except String OperatorDecl := do
  let retTy' ← substQualType env od.retTy
  let (params', bodyEnv) ← substParamList env od.params
  let body'? ← od.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { od with retTy := retTy', params := params', body := body'? }

/-- Substitute into a `FnDecl`. -/
def substFnDecl (env : SubstEnv) (fd : FnDecl) : Except String FnDecl := do
  let retTy' ← substQualType env fd.retTy
  let (params', bodyEnv) ← substParamList env fd.params
  let body'? ← fd.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { fd with retTy := retTy', params := params', body := body'? }

/-- Substitute into a `ClassDecl` (rewriting `name` to `instLocalName` and respecting
class-scope alias/field shadowing and inner member-template parameter shadowing). -/
partial def substClassDecl (env : SubstEnv) (instLocalName : String) (cd : ClassDecl) :
    Except String ClassDecl := do
  let baseTArgs'? ← cd.baseTemplateArgs.mapM (·.mapM (substTemplateArg env))
  -- Substitute class type aliases sequentially (later aliases may shadow template params)
  let mut clsEnv := env
  let mut aliases' : List (String × QualType) := []
  for (anm, aty) in cd.typeAliases do
    let aty' ← substQualType clsEnv aty
    aliases' := aliases' ++ [(anm, aty')]
    clsEnv := clsEnv.shadowType anm
  -- Substitute static constexpr members
  let mut consts' : List ConstexprDecl := []
  for c in cd.consts do
    let ty' ← substQualType clsEnv c.ty
    let init' ← substExpr clsEnv c.init
    consts' := consts' ++ [{ c with ty := ty', init := init' }]
    clsEnv := clsEnv.shadowVal c.name
  -- Substitute fields and defaults
  let fields' ← cd.fields.mapM (substFieldDecl clsEnv)
  let fieldDefaults' ← cd.fieldDefaults.mapM fun (nm, e) => do
    pure (nm, ← substExpr clsEnv e)
  -- Shadow member field names in method/ctor/dtor bodies
  let memberEnv := fields'.foldl (fun acc f =>
    match f.name with | some nm => acc.shadowVal nm | none => acc) clsEnv
  let nestedDecls' ← cd.nestedDecls.mapM fun nd =>
    match nd with
    | .classDecl subCd => do
      let subEnv := clsEnv.shadowType subCd.name
      pure (.classDecl (← substClassDecl subEnv subCd.name subCd))
    | .enumDecl ed => do
      let baseTy'? ← ed.baseTy.mapM (substQualType clsEnv)
      let items' ← ed.items.mapM fun it => do
        pure { it with val := ← it.val.mapM (substExpr clsEnv) }
      pure (.enumDecl { ed with baseTy := baseTy'?, items := items' })
    | .typedefDecl anm aty => do
      pure (.typedefDecl anm (← substQualType clsEnv aty))
    | other => pure other
  let staticAsserts' ← cd.staticAsserts.mapM fun (c, msg) => do
    pure (← substExpr clsEnv c, msg)
  let ctors' ← cd.ctors.mapM (substCtorDecl memberEnv instLocalName)
  let dtor'? ← cd.dtor.mapM (substDtorDecl memberEnv instLocalName)
  let methods' ← cd.methods.mapM (substMethodDecl memberEnv)
  let tmplMethods' ← cd.templateMethods.mapM fun (mtps, md) => do
    let mEnv := memberEnv.shadowTemplateParams mtps
    let mtps' ← mtps.mapM fun
      | .typeParam nm d? => do pure (.typeParam nm (← d?.mapM (substQualType mEnv)))
      | .nonTypeParam ty nm d? => do
        pure (.nonTypeParam (← substQualType mEnv ty) nm (← d?.mapM (substExpr mEnv)))
    pure (mtps', ← substMethodDecl mEnv md)
  let assignOps' ← cd.assignOps.mapM (substAssignOpDecl memberEnv instLocalName)
  let operators' ← cd.operators.mapM (substOperatorDecl memberEnv)
  pure {
    cd with
    name := instLocalName
    baseTemplateArgs := baseTArgs'?
    fields := fields'
    fieldDefaults := fieldDefaults'
    ctors := ctors'
    dtor := dtor'?
    methods := methods'
    templateMethods := tmplMethods'
    assignOps := assignOps'
    operators := operators'
    consts := consts'
    typeAliases := aliases'
    nestedDecls := nestedDecls'
    staticAsserts := staticAsserts'
  }

end LeanQbe.T.Frontend.C0.Cpp
