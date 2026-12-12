/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Capture-Avoiding Template Substitution, Pack Expansion & Fold Expansion (`TemplateSubst`)

Pure (non-`meta`) AST substitution engine for C++0 template instantiation:
* Exact ISO C++ `const` composition (`const T` with `T = u32*` -> `u32* const`) and
  reference collapsing (`[dcl.ref]/6`: `(X&)& -> X&`, `(X&)&& -> X&`, `(X&&)& -> X&`,
  `(X&&)&& -> X&&`).
* Lexical shadowing protection for local variables, parameters, `for`-init/`rangeFor`
  bindings, `using` type aliases, nested structs, and inner member-template parameters.
* Injected-class-name rewriting (`Foo` inside `template<...> struct Foo`) and dependent
  member lookup (`typename T::value_type`, `T::CAP`, `T::make(...)`).
* Fail-closed NTTP immutability & non-addressability (`N = 5`, `N++`, `&N` rejected loudly).
* Variadic parameter pack expansion (`typename... Ts`, `size_t... Ns`, `Ts... args`,
  `args...`, `sizeof...(Ts)`, `sizeof...(args)`) and ISO C++17 unary/binary/comma fold
  expression expansion (`(... op E)`, `(E op ...)`, `(I op ... op E)`, `(E op ... op I)`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Substitution environment binding type/NTTP params, variadic packs, and optional class self. -/
public structure SubstEnv : Type where
  typeMap : Std.HashMap String QualType := {}
  valMap : Std.HashMap String (QualType × Int) := {}
  typePackMap : Std.HashMap String (List QualType) := {}
  valPackMap : Std.HashMap String (QualType × List Int) := {}
  exprPackMap : Std.HashMap String (List CppExpr) := {}
  exprMap : Std.HashMap String CppExpr := {}
  packLens : Std.HashMap String Nat := {}
  /-- Local variable / parameter / field names that shadow type parameters in call position. -/
  shadowedVals : Std.HashSet String := {}
  /-- Compile-time environment (enum bases, aliases) for typed NTTP literal emission. -/
  constEnv : ConstEvalEnv := {}
  /-- `(rawTemplateName, instPath, isUnion)` when substituting inside a class template body. -/
  selfClass? : Option (String × List String × Bool) := none
  deriving Inhabited

def SubstEnv.shadowVal (env : SubstEnv) (nm : String) : SubstEnv :=
  { env with
    valMap := env.valMap.erase nm
    valPackMap := env.valPackMap.erase nm
    exprPackMap := env.exprPackMap.erase nm
    exprMap := env.exprMap.erase nm
    shadowedVals := env.shadowedVals.insert nm }

def SubstEnv.shadowType (env : SubstEnv) (nm : String) : SubstEnv :=
  let self' := match env.selfClass? with
    | some (rawNm, _, _) => if rawNm == nm then none else env.selfClass?
    | none => none
  { env with
    typeMap := env.typeMap.erase nm
    typePackMap := env.typePackMap.erase nm
    selfClass? := self' }

public def SubstEnv.shadowParams (env : SubstEnv) (ps : List ParamDecl) : SubstEnv :=
  ps.foldl (fun acc p => match p.name with | some nm => acc.shadowVal nm | none => acc) env

def SubstEnv.shadowTemplateParam (env : SubstEnv) (tp : TemplateParam) : SubstEnv :=
  match tp with
  | .typeParam nm _ | .typePackParam nm =>
    { (env.shadowType nm).shadowVal nm with shadowedVals := env.shadowedVals.erase nm }
  | .nonTypeParam _ nm _ | .nonTypePackParam _ nm =>
    (env.shadowType nm).shadowVal nm

def SubstEnv.shadowTemplateParams (env : SubstEnv) (tps : List TemplateParam) : SubstEnv :=
  tps.foldl SubstEnv.shadowTemplateParam env

/-- Lookup the length of any bound parameter pack (`exprPack`, `typePack`, or `valPack`). -/
def SubstEnv.lookupPackLen? (env : SubstEnv) (nm : String) : Option Nat :=
  if let some es := env.exprPackMap.get? nm then some es.length
  else if let some ts := env.typePackMap.get? nm then some ts.length
  else if let some (_, vs) := env.valPackMap.get? nm then some vs.length
  else env.packLens.get? nm

/-- Exact ISO C++ `const` composition: `const` does not apply to outer references. -/
public def composeQual (outerConst : Bool) (inner : QualType) : QualType :=
  if inner.isAnyRef then inner
  else { inner with isConst := outerConst || inner.isConst }

/-- ISO C++ `[dcl.ref]/6` reference collapsing. -/
public def mkRefCollapsed (isRVal : Bool) (inner : QualType) : QualType :=
  match inner.ty with
  | .ref _ => inner
  | .rvalRef e => if isRVal then inner else QualType.plain (.ref e)
  | _ => QualType.plain (if isRVal then .rvalRef inner else .ref inner)

private def selfClassTag (instPath : List String) (isUnion : Bool) : CppType :=
  if isUnion then .unionTag instPath true else .structTag instPath true

private def isEnvSelfName (env : SubstEnv) (nm : String) : Option (List String × Bool) :=
  match env.selfClass? with
  | some (rawNm, instPath, isUnion) => if nm == rawNm then some (instPath, isUnion) else none
  | none => none

mutual
  private partial def collectPacksQualType (env : SubstEnv) (qt : QualType) : List String :=
    match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .auto | .nullptrTy => []
    | .ptr e | .ref e | .rvalRef e | .array e _ | .optional e | .span e
    | .uniquePtr e | .boringArray e | .inplaceVector e _ => collectPacksQualType env e
    | .arrayExpr e lenE => collectPacksQualType env e ++ collectPacksExpr env lenE
    | .inplaceVectorExpr e capE => collectPacksQualType env e ++ collectPacksExpr env capE
    | .expected ok err => collectPacksQualType env ok ++ collectPacksQualType env err
    | .tuple ts => ts.foldl (fun acc t => acc ++ collectPacksQualType env t) []
    | .fnPtr ret ps =>
      ps.foldl (fun acc t => acc ++ collectPacksQualType env t) (collectPacksQualType env ret)
    | .anonAggregate _ flds =>
      flds.foldl (fun acc f =>
        acc ++ collectPacksQualType env f.ty ++
          (match f.bitWidthExpr with | some e => collectPacksExpr env e | none => [])) []
    | .named (head :: _) false | .structTag (head :: _) false
    | .unionTag (head :: _) false | .enumTag (head :: _) false =>
      if env.typePackMap.contains head then [head] else []
    | .named _ _ | .structTag _ _ | .unionTag _ _ | .enumTag _ _ => []
    | .templateApp _ _ args _ =>
      args.foldl (fun acc a => acc ++ collectPacksTemplateArg env a) []

  private partial def collectPacksTemplateArg (env : SubstEnv) (arg : TemplateArg) : List String :=
    match arg with
    | .typeArg ty => collectPacksQualType env ty
    | .exprArg e => collectPacksExpr env e
    | .packExpandType ty => collectPacksQualType env ty
    | .packExpandExpr e => collectPacksExpr env e

  private partial def collectPacksExpr (env : SubstEnv) (e : CppExpr) : List String :=
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .thisExpr => []
    | .sizeofPack _ => []
    | .packExpand s => collectPacksExpr env s
    | .foldExpr _ _ lhs rhs? =>
      collectPacksExpr env lhs ++
        (match rhs? with | some r => collectPacksExpr env r | none => [])
    | .var nm =>
      if env.exprPackMap.contains nm || env.valPackMap.contains nm then [nm] else []
    | .qualVar (head :: _ :: _) false =>
      if env.typePackMap.contains head then [head] else []
    | .qualVar _ _ => []
    | .cast ty s | .staticCast ty s | .reinterpretCast ty s =>
      collectPacksQualType env ty ++ collectPacksExpr env s
    | .sizeofTy ty | .alignofTy ty | .offsetof ty _ => collectPacksQualType env ty
    | .sizeofExpr s | .unary _ s | .field s _ | .arrow s _ | .stdMove s => collectPacksExpr env s
    | .binary _ l r | .index l r => collectPacksExpr env l ++ collectPacksExpr env r
    | .ternary c t f =>
      collectPacksExpr env c ++ collectPacksExpr env t ++ collectPacksExpr env f
    | .call path isG args =>
      let headPs := match isG, path with
        | false, head :: _ =>
          if env.typePackMap.contains head || env.exprPackMap.contains head ||
              env.valPackMap.contains head then [head] else []
        | _, _ => []
      args.foldl (fun acc a => acc ++ collectPacksExpr env a) headPs
    | .callExpr c args | .methodCall c _ args | .arrowMethodCall c _ args =>
      args.foldl (fun acc a => acc ++ collectPacksExpr env a) (collectPacksExpr env c)
    | .ctorCall ty args =>
      args.foldl (fun acc a => acc ++ collectPacksExpr env a) (collectPacksQualType env ty)
    | .stdCall _ tys args =>
      let p1 := tys.foldl (fun acc t => acc ++ collectPacksQualType env t) []
      args.foldl (fun acc a => acc ++ collectPacksExpr env a) p1
    | .optSome ty? v =>
      (match ty? with | some t => collectPacksQualType env t | none => []) ++
        collectPacksExpr env v
    | .optNone ty? => match ty? with | some t => collectPacksQualType env t | none => []
    | .expOk o? er? v? =>
      (match o? with | some t => collectPacksQualType env t | none => []) ++
        (match er? with | some t => collectPacksQualType env t | none => []) ++
        (match v? with | some v => collectPacksExpr env v | none => [])
    | .expErr o? er? v =>
      (match o? with | some t => collectPacksQualType env t | none => []) ++
        (match er? with | some t => collectPacksQualType env t | none => []) ++
        collectPacksExpr env v
    | .spanMake ty? p l =>
      (match ty? with | some t => collectPacksQualType env t | none => []) ++
        collectPacksExpr env p ++ collectPacksExpr env l
    | .tupleLit es => es.foldl (fun acc a => acc ++ collectPacksExpr env a) []
    | .lambda _ caps ps rt? _ _ =>
      let p1 := caps.foldl (fun acc c => match c with
        | .initVal _ ie | .initRef _ ie => acc ++ collectPacksExpr env ie
        | .byVal nm | .byRef nm =>
          if env.exprPackMap.contains nm || env.valPackMap.contains nm then acc ++ [nm] else acc
        | .thisCap => acc) []
      let p2 := ps.foldl (fun acc p => acc ++ collectPacksQualType env p.ty ++
        (match p.defaultVal with | some d => collectPacksExpr env d | none => [])) p1
      match rt? with
      | some r => p2 ++ collectPacksQualType env r
      | none => p2
    | .templateCall _ _ targs _ args =>
      let p1 := targs.foldl (fun acc a => acc ++ collectPacksTemplateArg env a) []
      args.foldl (fun acc a => acc ++ collectPacksExpr env a) p1
    | .templateQualVar _ _ targs _ =>
      targs.foldl (fun acc a => acc ++ collectPacksTemplateArg env a) []
    | .methodTemplateCall obj _ _ targs args =>
      let p1 := collectPacksExpr env obj
      let p2 := targs.foldl (fun acc a => acc ++ collectPacksTemplateArg env a) p1
      args.foldl (fun acc a => acc ++ collectPacksExpr env a) p2
end

private def checkPackLengths (env : SubstEnv) (packs : List String) : Except String Nat := do
  let mut len? : Option Nat := none
  for pnm in packs do
    let some n := env.lookupPackLen? pnm
      | throw s!"internal error: unknown parameter pack '{pnm}'"
    match len? with
    | none => len? := some n
    | some prev =>
      if prev != n then
        throw s!"mismatched parameter pack lengths in expansion ({prev} vs {n})"
  pure (len?.getD 0)

private def envForPackIndex (env : SubstEnv) (packs : List String) (idx : Nat) :
    Except String SubstEnv := do
  let mut cur := env
  for pnm in packs do
    if let some es := cur.exprPackMap.get? pnm then
      let some ei := es[idx]? | throw s!"pack index {idx} out of range for '{pnm}'"
      cur := { cur with exprPackMap := cur.exprPackMap.erase pnm
                        exprMap := cur.exprMap.insert pnm ei
                        packLens := cur.packLens.insert pnm es.length }
    else if let some ts := cur.typePackMap.get? pnm then
      let some ti := ts[idx]? | throw s!"pack index {idx} out of range for '{pnm}'"
      cur := { cur with typePackMap := cur.typePackMap.erase pnm
                        typeMap := cur.typeMap.insert pnm ti
                        packLens := cur.packLens.insert pnm ts.length }
    else if let some (vty, vs) := cur.valPackMap.get? pnm then
      let some vi := vs[idx]? | throw s!"pack index {idx} out of range for '{pnm}'"
      cur := { cur with valPackMap := cur.valPackMap.erase pnm
                        valMap := cur.valMap.insert pnm (vty, vi)
                        packLens := cur.packLens.insert pnm vs.length }
    else
      throw s!"internal error: missing pack binding for '{pnm}'"
  pure cur

private def rewriteDependentTemplatePath (env : SubstEnv) (path : List String)
    (isG : Bool) : Except String (List String × Bool) := do
  if isG then return (path, true)
  match path with
  | head :: rest =>
    if rest.isEmpty then return (path, false)
    if env.typePackMap.contains head then
      throw s!"unexpanded type parameter pack '{head}' (use '...' or 'sizeof...')"
    if let some sub := env.typeMap.get? head then
      match sub.ty with
      | .structTag p g | .named p g | .unionTag p g | .enumTag p g =>
        return (p ++ rest, g)
      | other =>
        let rStr := String.intercalate "::" rest
        throw s!"cannot access nested template '::{rStr}' on non-class type {repr other}"
    if let some (instPath, _) := isEnvSelfName env head then
      return (instPath ++ rest, true)
    pure (path, false)
  | [] => pure (path, false)

private def ppFoldOp : FoldOp → String
  | .comma => ","
  | .bin .add => "+" | .bin .sub => "-" | .bin .mul => "*" | .bin .div => "/" | .bin .mod => "%"
  | .bin .bitand => "&" | .bin .bitor => "|" | .bin .bitxor => "^"
  | .bin .shl => "<<" | .bin .shr => ">>"
  | .bin .eq => "==" | .bin .ne => "!=" | .bin .lt => "<" | .bin .le => "<="
  | .bin .gt => ">" | .bin .ge => ">="
  | .bin .logand => "&&" | .bin .logor => "||"

mutual
  /-- Capture-avoiding substitution into a `QualType` (rejecting unexpanded type packs). -/
  public partial def substQualType (env : SubstEnv) (qt : QualType) : Except String QualType := do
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
    | .fnPtr ret ps =>
      pure {
        ty := .fnPtr (← substQualType env ret) (← ps.mapM (substQualType env))
        isConst := qt.isConst
      }
    | .anonAggregate isU flds =>
      let flds' ← flds.mapM (substFieldDecl env)
      pure { ty := .anonAggregate isU flds', isConst := qt.isConst }
    | .named path isG =>
      if !isG then
        match path with
        | [nm] =>
          if env.typePackMap.contains nm then
            throw s!"unexpanded type parameter pack '{nm}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? nm then
            return composeQual qt.isConst sub
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return { ty := selfClassTag instPath isUnion, isConst := qt.isConst }
          pure qt
        | head :: rest =>
          if env.typePackMap.contains head then
            throw s!"unexpanded type parameter pack '{head}' (use '...' or 'sizeof...')"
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
            return { ty := .named (instPath ++ rest) true, isConst := qt.isConst }
          pure qt
        | [] => pure qt
      else pure qt
    | .structTag path isG =>
      if !isG then
        match path with
        | [nm] =>
          if env.typePackMap.contains nm then
            throw s!"unexpanded type parameter pack '{nm}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? nm then
            return composeQual qt.isConst sub
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return { ty := selfClassTag instPath isUnion, isConst := qt.isConst }
          pure qt
        | head :: rest =>
          if env.typePackMap.contains head then
            throw s!"unexpanded type parameter pack '{head}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? head then
            match sub.ty with
            | .structTag p g | .named p g | .unionTag p g | .enumTag p g =>
              return { ty := .structTag (p ++ rest) g, isConst := qt.isConst }
            | .templateApp tp tg targs ttail =>
              return { ty := .templateApp tp tg targs (ttail ++ rest), isConst := qt.isConst }
            | other =>
              throw (s!"cannot access nested type '::{String.intercalate "::" rest}' " ++
                s!"on non-class type {repr other}")
          if let some (instPath, _) := isEnvSelfName env head then
            return { ty := .structTag (instPath ++ rest) true, isConst := qt.isConst }
          pure qt
        | [] => pure qt
      else pure qt
    | .unionTag path isG =>
      if !isG then
        match path with
        | [nm] =>
          if env.typePackMap.contains nm then
            throw s!"unexpanded type parameter pack '{nm}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? nm then
            return composeQual qt.isConst sub
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return { ty := selfClassTag instPath isUnion, isConst := qt.isConst }
          pure qt
        | head :: rest =>
          if env.typePackMap.contains head then
            throw s!"unexpanded type parameter pack '{head}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? head then
            match sub.ty with
            | .structTag p g | .named p g | .unionTag p g | .enumTag p g =>
              return { ty := .unionTag (p ++ rest) g, isConst := qt.isConst }
            | .templateApp tp tg targs ttail =>
              return { ty := .templateApp tp tg targs (ttail ++ rest), isConst := qt.isConst }
            | other =>
              throw (s!"cannot access nested type '::{String.intercalate "::" rest}' " ++
                s!"on non-class type {repr other}")
          if let some (instPath, _) := isEnvSelfName env head then
            return { ty := .unionTag (instPath ++ rest) true, isConst := qt.isConst }
          pure qt
        | [] => pure qt
      else pure qt
    | .enumTag path isG =>
      if !isG then
        match path with
        | [nm] =>
          if env.typePackMap.contains nm then
            throw s!"unexpanded type parameter pack '{nm}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? nm then
            return composeQual qt.isConst sub
          pure qt
        | head :: rest =>
          if env.typePackMap.contains head then
            throw s!"unexpanded type parameter pack '{head}' (use '...' or 'sizeof...')"
          if let some sub := env.typeMap.get? head then
            match sub.ty with
            | .structTag p g | .named p g | .unionTag p g | .enumTag p g =>
              return { ty := .enumTag (p ++ rest) g, isConst := qt.isConst }
            | .templateApp tp tg targs ttail =>
              return { ty := .templateApp tp tg targs (ttail ++ rest), isConst := qt.isConst }
            | other =>
              throw (s!"cannot access nested type '::{String.intercalate "::" rest}' " ++
                s!"on non-class type {repr other}")
          if let some (instPath, _) := isEnvSelfName env head then
            return { ty := .enumTag (instPath ++ rest) true, isConst := qt.isConst }
          pure qt
        | [] => pure qt
      else pure qt
    | .templateApp path isG args tail =>
      let (path', isG') ← rewriteDependentTemplatePath env path isG
      let args' ← substTemplateArgList env args
      pure { ty := .templateApp path' isG' args' tail, isConst := qt.isConst }

  /-- Substitute and expand a template argument list (handling `Ts...` and `Ns...`). -/
  public partial def substTemplateArgList (env : SubstEnv) (args : List TemplateArg) :
      Except String (List TemplateArg) := do
    let mut out : List TemplateArg := []
    for arg in args do
      match arg with
      | .typeArg ty => out := out ++ [.typeArg (← substQualType env ty)]
      | .exprArg e => out := out ++ [.exprArg (← substExpr env e)]
      | .packExpandType tyPat =>
        let packs := dedupStrList (collectPacksQualType env tyPat)
        if packs.isEmpty then
          throw "template argument pack expansion '...' contains no unexpanded parameter pack"
        let n ← checkPackLengths env packs
        for i in [:n] do
          let ei ← envForPackIndex env packs i
          out := out ++ [.typeArg (← substQualType ei tyPat)]
      | .packExpandExpr ePat =>
        let packs := dedupStrList (collectPacksExpr env ePat)
        if packs.isEmpty then
          throw "template argument pack expansion '...' contains no unexpanded parameter pack"
        let n ← checkPackLengths env packs
        for i in [:n] do
          let ei ← envForPackIndex env packs i
          out := out ++ [.exprArg (← substExpr ei ePat)]
    pure out

  /-- Substitute and expand an expression argument list (handling `args...`, `(args + 1)...`). -/
  public partial def substExprList (env : SubstEnv) (args : List CppExpr) :
      Except String (List CppExpr) := do
    let mut out : List CppExpr := []
    for a in args do
      match a with
      | .packExpand pat =>
        let packs := dedupStrList (collectPacksExpr env pat)
        if packs.isEmpty then
          throw "pack expansion '...' does not contain any unexpanded parameter pack"
        let n ← checkPackLengths env packs
        for i in [:n] do
          let ei ← envForPackIndex env packs i
          out := out ++ [← substExpr ei pat]
      | other =>
        out := out ++ [← substExpr env other]
    pure out

  public partial def substFieldDecl (env : SubstEnv) (f : CppFieldDecl) : Except String CppFieldDecl
      := do
    let ty' ← substQualType env f.ty
    let bwE'? ← f.bitWidthExpr.mapM (substExpr env)
    pure { f with ty := ty', bitWidthExpr := bwE'? }

  /-- Expand an ISO C++17 unary or binary fold expression in value position. -/
  private partial def expandFoldExpr (env : SubstEnv) (kind : FoldKind) (op : FoldOp)
      (lhs : CppExpr) (rhs? : Option CppExpr) : Except String CppExpr := do
    match kind with
    | .unaryLeft | .unaryRight =>
      let packs := dedupStrList (collectPacksExpr env lhs)
      if packs.isEmpty then
        throw "fold expression does not contain an unexpanded parameter pack"
      let n ← checkPackLengths env packs
      if n == 0 then
        match op with
        | .bin .logand => pure (.boolLit true)
        | .bin .logor => pure (.boolLit false)
        | .comma => throw "comma fold expression is only supported as a statement"
        | .bin _ =>
          throw (s!"unary fold expression with operator '{ppFoldOp op}' " ++
            "cannot be applied to an empty parameter pack")
      else
        let bop ← match op with
          | .bin b => pure b
          | .comma => throw "comma fold expression is only supported as a statement"
        let mut items : List CppExpr := []
        for i in [:n] do
          let ei ← envForPackIndex env packs i
          items := items ++ [← substExpr ei lhs]
        match kind with
        | .unaryLeft =>
          pure (items.tail.foldl (fun acc x => .binary bop acc x) items.head!)
        | _ =>
          pure (items.dropLast.foldr (fun x acc => .binary bop x acc) items.getLast!)
    | .binary =>
      let some rhs := rhs?
        | throw "internal error: binary fold expression missing right operand"
      let bop ← match op with
        | .bin b => pure b
        | .comma => throw "comma fold expression is only supported as a statement"
      let lhsPacks := dedupStrList (collectPacksExpr env lhs)
      let rhsPacks := dedupStrList (collectPacksExpr env rhs)
      if !lhsPacks.isEmpty && !rhsPacks.isEmpty then
        throw "binary fold expression cannot contain unexpanded parameter packs on both sides"
      if lhsPacks.isEmpty && rhsPacks.isEmpty then
        throw "fold expression does not contain an unexpanded parameter pack"
      if !lhsPacks.isEmpty then
        -- Binary right fold: `(E op ... op I)` -> `E_0 op (E_1 op ... (E_{n-1} op I))`
        let n ← checkPackLengths env lhsPacks
        let initE ← substExpr env rhs
        let mut items : List CppExpr := []
        for i in [:n] do
          let ei ← envForPackIndex env lhsPacks i
          items := items ++ [← substExpr ei lhs]
        pure (items.foldr (fun x acc => .binary bop x acc) initE)
      else
        -- Binary left fold: `(I op ... op E)` -> `(((I op E_0) op E_1) ... op E_{n-1})`
        let n ← checkPackLengths env rhsPacks
        let initE ← substExpr env lhs
        let mut items : List CppExpr := []
        for i in [:n] do
          let ei ← envForPackIndex env rhsPacks i
          items := items ++ [← substExpr ei rhs]
        pure (items.foldl (fun acc x => .binary bop acc x) initE)

  /-- Capture-avoiding substitution into a `CppExpr` (enforcing NTTP & pack soundness). -/
  public partial def substExpr (env : SubstEnv) (e : CppExpr) : Except String CppExpr := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .thisExpr => pure e
    | .sizeofPack nm =>
      match env.lookupPackLen? nm with
      | some n => pure (.intLit (Int.ofNat n) .ull true)
      | none => throw s!"'sizeof...({nm})' operand '{nm}' is not a parameter pack"
    | .packExpand _ =>
      throw "parameter pack expansion '...' is only valid in argument or template argument lists"
    | .foldExpr kind op lhs rhs? =>
      expandFoldExpr env kind op lhs rhs?
    | .var nm =>
      if let some subE := env.exprMap.get? nm then
        pure subE
      else if let some (cty, val) := env.valMap.get? nm then
        let rcty := resolveConstAlias env.constEnv cty
        let mkFallbackLit (v : Int) : CppExpr :=
          if v < 0 then CppExpr.intLit v .ll true
          else if v > 2147483647 then CppExpr.intLit v .ull true
          else CppExpr.intLit v .none true
        match rcty.ty with
        | .enumTag p _ =>
          let lit := match lookupConstEnumBase? env.constEnv p with
            | some bty => mkTypedConstExpr env.constEnv bty val
            | none => mkFallbackLit val
          pure (.cast { rcty with isConst := false } lit)
        | .named p _ =>
          match lookupConstEnumBase? env.constEnv p with
          | some bty =>
            let lit := mkTypedConstExpr env.constEnv bty val
            pure (.cast { rcty with isConst := false } lit)
          | none => pure (mkTypedConstExpr env.constEnv rcty val)
        | _ => pure (mkTypedConstExpr env.constEnv rcty val)
      else if env.exprPackMap.contains nm || env.valPackMap.contains nm then
        throw s!"unexpanded parameter pack '{nm}' (use '...', 'sizeof...', or a fold expression)"
      else pure e
    | .qualVar path isG =>
      if !isG then
        match path with
        | head :: rest =>
          if !rest.isEmpty then
            if env.typePackMap.contains head then
              throw s!"unexpanded type parameter pack '{head}' (use '...' or 'sizeof...')"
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
              return .qualVar (instPath ++ rest) true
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
      if env.valMap.contains nm || env.valPackMap.contains nm then
        throw s!"cannot take address of non-type template parameter '{nm}'"
      if let some subE := env.exprMap.get? nm then
        pure (.unary .addrOf subE)
      else if env.exprPackMap.contains nm then
        throw s!"unexpanded parameter pack '{nm}' (use '...', 'sizeof...', or a fold expression)"
      else pure e
    | .unary op s => pure (.unary op (← substExpr env s))
    | .binary op l r => pure (.binary op (← substExpr env l) (← substExpr env r))
    | .ternary c t f => pure (.ternary (← substExpr env c) (← substExpr env t) (← substExpr env f))
    | .field b fld => pure (.field (← substExpr env b) fld)
    | .arrow p fld => pure (.arrow (← substExpr env p) fld)
    | .index a i => pure (.index (← substExpr env a) (← substExpr env i))
    | .call path isG args =>
      let args' ← substExprList env args
      if !isG then
        match path with
        | [nm] =>
          if let some (.var realNm) := env.exprMap.get? nm then
            return .call [realNm] false args'
          if env.exprPackMap.contains nm then
            throw s!"unexpanded parameter pack '{nm}' in call"
          if env.shadowedVals.contains nm then
            return .call [nm] false args'
          if let some sub := env.typeMap.get? nm then
            return .ctorCall sub args'
          if let some (instPath, isUnion) := isEnvSelfName env nm then
            return .ctorCall (QualType.plain (selfClassTag instPath isUnion)) args'
          pure (.call path false args')
        | head :: rest =>
          if env.typePackMap.contains head then
            throw s!"unexpanded type parameter pack '{head}'"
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
            return .call (instPath ++ rest) true args'
          pure (.call path false args')
        | [] => pure (.call path false args')
      else pure (.call path true args')
    | .callExpr callee args =>
      pure (.callExpr (← substExpr env callee) (← substExprList env args))
    | .methodCall o m args =>
      pure (.methodCall (← substExpr env o) m (← substExprList env args))
    | .arrowMethodCall p m args =>
      pure (.arrowMethodCall (← substExpr env p) m (← substExprList env args))
    | .ctorCall ty args =>
      pure (.ctorCall (← substQualType env ty) (← substExprList env args))
    | .stdMove s => pure (.stdMove (← substExpr env s))
    | .stdCall fn tys args =>
      pure (.stdCall fn (← tys.mapM (substQualType env)) (← substExprList env args))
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
    | .tupleLit es => pure (.tupleLit (← substExprList env es))
    | .lambda defCap caps ps rt? isMut body =>
      let caps' ← caps.mapM fun
        | .initVal nm ie => do pure (.initVal nm (← substExpr env ie))
        | .initRef nm ie => do pure (.initRef nm (← substExpr env ie))
        | .byVal nm => do
          if let some (.var realNm) := env.exprMap.get? nm then pure (.byVal realNm)
          else if env.exprPackMap.contains nm || env.valPackMap.contains nm then
            throw s!"unexpanded parameter pack '{nm}' in lambda capture"
          else pure (.byVal nm)
        | .byRef nm => do
          if let some (.var realNm) := env.exprMap.get? nm then pure (.byRef realNm)
          else if env.exprPackMap.contains nm || env.valPackMap.contains nm then
            throw s!"unexpanded parameter pack '{nm}' in lambda capture"
          else pure (.byRef nm)
        | .thisCap => pure .thisCap
      let mut cur := env
      let mut ps' : List ParamDecl := []
      for p in ps do
        let ty' ← substQualType cur p.ty
        let def'? ← p.defaultVal.mapM (substExpr cur)
        let p' := { p with ty := ty', defaultVal := def'? }
        ps' := ps' ++ [p']
        if let some nm := p'.name then cur := cur.shadowVal nm
      let rt'? ← rt?.mapM (substQualType cur)
      let env2 := caps'.foldl (fun acc c => match c with
        | .initVal nm _ | .initRef nm _ => acc.shadowVal nm
        | _ => acc) cur
      let (body', _) ← substStmtList env2 body
      pure (.lambda defCap caps' ps' rt'? isMut body')
    | .templateCall path isG targs tail args =>
      let (path', isG') ← rewriteDependentTemplatePath env path isG
      let targs' ← substTemplateArgList env targs
      let args' ← substExprList env args
      pure (.templateCall path' isG' targs' tail args')
    | .templateQualVar path isG targs tail =>
      let (path', isG') ← rewriteDependentTemplatePath env path isG
      let targs' ← substTemplateArgList env targs
      pure (.templateQualVar path' isG' targs' tail)
    | .methodTemplateCall obj isArrow meth targs args =>
      let obj' ← substExpr env obj
      let targs' ← substTemplateArgList env targs
      let args' ← substExprList env args
      pure (.methodTemplateCall obj' isArrow meth targs' args')

  /-- Capture-avoiding substitution into a `CppLVal` (rejects modifying NTTPs or bare packs). -/
  public partial def substLVal (env : SubstEnv) (lv : CppLVal) : Except String CppLVal := do
    match lv with
    | .var nm =>
      if let some (.var realNm) := env.exprMap.get? nm then
        return .var realNm
      if env.valMap.contains nm || env.valPackMap.contains nm then
        throw s!"cannot modify non-type template parameter '{nm}'"
      if env.exprPackMap.contains nm then
        throw s!"unexpanded parameter pack '{nm}'"
      pure (.var nm)
    | .deref p => pure (.deref (← substExpr env p))
    | .arrow p fld => pure (.arrow (← substExpr env p) fld)
    | .index a i => pure (.index (← substExpr env a) (← substExpr env i))
    | .dot b fld => pure (.dot (← substLVal env b) fld)
    | .exprDot b fld => pure (.exprDot (← substExpr env b) fld)

  private partial def expandCommaFoldStmt (env : SubstEnv) (kind : FoldKind)
      (lhs : CppExpr) (rhs? : Option CppExpr) : Except String CppStmt := do
    let exprs : List CppExpr ← match kind with
      | .unaryLeft | .unaryRight =>
        let packs := dedupStrList (collectPacksExpr env lhs)
        if packs.isEmpty then
          throw "fold expression does not contain an unexpanded parameter pack"
        let n ← checkPackLengths env packs
        let mut items : List CppExpr := []
        for i in [:n] do
          let ei ← envForPackIndex env packs i
          items := items ++ [← substExpr ei lhs]
        pure items
      | .binary =>
        let some rhs := rhs?
          | throw "internal error: binary fold expression missing right operand"
        let lhsPacks := dedupStrList (collectPacksExpr env lhs)
        let rhsPacks := dedupStrList (collectPacksExpr env rhs)
        if !lhsPacks.isEmpty && !rhsPacks.isEmpty then
          throw "binary fold expression cannot contain unexpanded parameter packs on both sides"
        if lhsPacks.isEmpty && rhsPacks.isEmpty then
          throw "fold expression does not contain an unexpanded parameter pack"
        if !lhsPacks.isEmpty then
          let n ← checkPackLengths env lhsPacks
          let initE ← substExpr env rhs
          let mut items : List CppExpr := []
          for i in [:n] do
            let ei ← envForPackIndex env lhsPacks i
            items := items ++ [← substExpr ei lhs]
          pure (items ++ [initE])
        else
          let n ← checkPackLengths env rhsPacks
          let initE ← substExpr env lhs
          let mut items : List CppExpr := []
          for i in [:n] do
            let ei ← envForPackIndex env rhsPacks i
            items := items ++ [← substExpr ei rhs]
          pure (initE :: items)
    match exprs with
    | [] => pure .empty
    | [single] => pure (.exprStmt single)
    | many => pure (.block (many.map .exprStmt))

  private partial def substUsingDecl (env : SubstEnv) (u : UsingDecl) :
      Except String (UsingDecl × SubstEnv) := do
    match u with
    | .typeAlias alias tgt =>
      let tgt' ← substQualType env tgt
      pure (.typeAlias alias tgt', env.shadowType alias)
    | other => pure (other, env)

  /-- Capture-avoiding substitution through a lexical statement sequence, tracking shadowing. -/
  public partial def substStmtList (env : SubstEnv) (stmts : List CppStmt) :
      Except String (List CppStmt × SubstEnv) := do
    let mut cur := env
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next) ← substStmt cur s
      cur := next
      out := out ++ [s']
    pure (out, cur)

  /-- Capture-avoiding substitution into a single `CppStmt`. -/
  public partial def substStmt (env : SubstEnv) (s : CppStmt) : Except String (CppStmt × SubstEnv)
      := do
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
        | .ctorArgs es => pure (CppInitVal.ctorArgs (← substExprList env es))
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
      let args' ← substExprList env args
      pure (.ctorDecl ty' nm args', env.shadowVal nm)
    | .assign lv op? rhs =>
      pure (.assign (← substLVal env lv) op? (← substExpr env rhs), env)
    | .incDec lv isInc =>
      pure (.incDec (← substLVal env lv) isInc, env)
    | .exprStmt (.foldExpr kind .comma lhs rhs?) =>
      pure (← expandCommaFoldStmt env kind lhs rhs?, env)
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
      let args' ← substExprList env args
      let (fn', isG') ←
        if isG then pure (fn, true)
        else match fn with
        | [nm] =>
          if let some (.var realNm) := env.exprMap.get? nm then
            pure ([realNm], false)
          else if env.exprPackMap.contains nm then
            throw s!"unexpanded parameter pack '{nm}' in call statement"
          else pure (fn, false)
        | head :: rest =>
          if env.typePackMap.contains head then
            throw s!"unexpanded type parameter pack '{head}' in call statement"
          else if let some sub := env.typeMap.get? head then
            match sub.ty with
            | .structTag p g | .named p g | .unionTag p g => pure (p ++ rest, g)
            | other =>
              let mStr := String.intercalate "::" rest
              throw s!"cannot call '::{mStr}' on non-class type {repr other}"
          else if let some (instPath, _) := isEnvSelfName env head then
            pure (instPath ++ rest, true)
          else pure (fn, false)
        | [] => pure (fn, false)
      pure (.callStmt tgts' fn' isG' args', cur)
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
    | .retStmt vs => pure (.retStmt (← substExprList env vs), env)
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

/-- Substitute into a parameter list, expanding function parameter packs `Ts... args` into
concrete `__pack_args_0, ..., __pack_args_{k-1}` parameters and binding `exprPackMap`. -/
public def substParamList (env : SubstEnv) (params : List ParamDecl) :
    Except String (List ParamDecl × SubstEnv) := do
  let mut cur := env
  let mut out : List ParamDecl := []
  for p in params do
    if p.isPack then
      let packs := dedupStrList (collectPacksQualType cur p.ty)
      if packs.isEmpty then
        throw "function parameter pack does not reference any template parameter pack"
      let n ← checkPackLengths cur packs
      let mut packVars : List CppExpr := []
      for i in [:n] do
        let ei ← envForPackIndex cur packs i
        let ty_i ← substQualType ei p.ty
        let nm_i := p.name.map fun pnm => s!"__pack_{pnm}_{i}"
        out := out ++ [{ p with ty := ty_i, name := nm_i, defaultVal := none, isPack := false }]
        if let some rnm := nm_i then
          packVars := packVars ++ [.var rnm]
          cur := cur.shadowVal rnm
      if let some pnm := p.name then
        cur := { cur.shadowVal pnm with exprPackMap := cur.exprPackMap.insert pnm packVars }
    else
      let ty' ← substQualType cur p.ty
      let def'? ← p.defaultVal.mapM (substExpr cur)
      out := out ++ [{ p with ty := ty', defaultVal := def'? }]
      if let some nm := p.name then
        cur := cur.shadowVal nm
  pure (out, cur)

/-- Substitute into a `MethodDecl`. -/
public def substMethodDecl (env : SubstEnv) (md : MethodDecl) : Except String MethodDecl := do
  let retTy' ← substQualType env md.retTy
  let (params', bodyEnv) ← substParamList env md.params
  let body'? ← md.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { md with retTy := retTy', params := params', body := body'? }

/-- Substitute into a `CtorDecl` (rewriting `className` to `instLocalName`). -/
public def substCtorDecl (env : SubstEnv) (instLocalName : String) (c : CtorDecl) :
    Except String CtorDecl := do
  let (params', bodyEnv) ← substParamList env c.params
  let inits' ← c.inits.mapM fun mi => do
    pure { mi with args := ← substExprList bodyEnv mi.args }
  let body'? ← c.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { c with className := instLocalName, params := params', inits := inits', body := body'? }

/-- Substitute into a `DtorDecl` (rewriting `className` to `instLocalName`). -/
public def substDtorDecl (env : SubstEnv) (instLocalName : String) (d : DtorDecl) :
    Except String DtorDecl := do
  let body'? ← d.body.mapM fun ss => do
    let (ss', _) ← substStmtList env ss
    pure ss'
  pure { d with className := instLocalName, body := body'? }

/-- Substitute into an `AssignOpDecl` (rewriting `className` to `instLocalName`). -/
public def substAssignOpDecl (env : SubstEnv) (instLocalName : String) (a : AssignOpDecl) :
    Except String AssignOpDecl := do
  let retTy' ← substQualType env a.retTy
  let ([p'], bodyEnv) ← substParamList env [a.param]
    | throw "internal error: unexpected assignOp param list"
  let body'? ← a.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { a with className := instLocalName, retTy := retTy', param := p', body := body'? }

/-- Substitute into an `OperatorDecl`. -/
public def substOperatorDecl (env : SubstEnv) (od : OperatorDecl) : Except String OperatorDecl := do
  let retTy' ← substQualType env od.retTy
  let (params', bodyEnv) ← substParamList env od.params
  let body'? ← od.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { od with retTy := retTy', params := params', body := body'? }

/-- Substitute into a `FnDecl`. -/
public def substFnDecl (env : SubstEnv) (fd : FnDecl) : Except String FnDecl := do
  let retTy' ← substQualType env fd.retTy
  let (params', bodyEnv) ← substParamList env fd.params
  let body'? ← fd.body.mapM fun ss => do
    let (ss', _) ← substStmtList bodyEnv ss
    pure ss'
  pure { fd with retTy := retTy', params := params', body := body'? }

/-- Substitute a base-class path specifier (`: Base`, `: Base<T>`, `: T::Inner`).
Returns `(isGlobal', path', baseTemplateArgs'?, renamedShortPair?)`. -/
private def substBasePath (env : SubstEnv) (isG : Bool) (path : List String)
    (bTArgs? : Option (List TemplateArg)) :
    Except String (Bool × List String × Option (List TemplateArg) × Option (String × String)) := do
  match bTArgs? with
  | some targs =>
    let (p', g') ← rewriteDependentTemplatePath env path isG
    let targs' ← substTemplateArgList env targs
    pure (g', p', some targs', none)
  | none =>
    if isG then return (true, path, none, none)
    match path with
    | [nm] =>
      if env.typePackMap.contains nm then
        throw s!"unexpanded type parameter pack '{nm}' in base class specifier"
      if let some sub := env.typeMap.get? nm then
        match sub.ty with
        | .structTag p g | .named p g | .unionTag p g =>
          let newShort := p.getLastD nm
          pure (g, p, none, if newShort != nm then some (nm, newShort) else none)
        | .templateApp tp tg targs [] =>
          pure (tg, tp, some targs, none)
        | other =>
          throw s!"cannot inherit from non-class type {repr other}"
      else if let some (instPath, _) := isEnvSelfName env nm then
        pure (true, instPath, none, none)
      else
        pure (false, path, none, none)
    | head :: rest =>
      if env.typePackMap.contains head then
        throw s!"unexpanded type parameter pack '{head}' in base class specifier"
      if let some sub := env.typeMap.get? head then
        match sub.ty with
        | .structTag p g | .named p g | .unionTag p g =>
          pure (g, p ++ rest, none, none)
        | other =>
          throw s!"cannot inherit from nested type on non-class {repr other}"
      else if let some (instPath, _) := isEnvSelfName env head then
        pure (true, instPath ++ rest, none, none)
      else
        pure (false, path, none, none)
    | [] => pure (false, path, none, none)

/-- Substitute into a `ClassDecl` (rewriting `name` to `instLocalName` and respecting
class-scope alias/field shadowing and inner member-template parameter shadowing). -/
public partial def substClassDecl (env : SubstEnv) (instLocalName : String) (cd : ClassDecl) :
    Except String ClassDecl := do
  let (baseCls'?, baseTArgs'?, baseRename?) ← match cd.baseClass with
    | some (bIsG, bPath) =>
      let (g', p', bt'?, ren?) ← substBasePath env bIsG bPath cd.baseTemplateArgs
      pure (some (g', p'), bt'?, ren?)
    | none =>
      let bt'? ← cd.baseTemplateArgs.mapM (substTemplateArgList env)
      pure (none, bt'?, none)
  let bases' ← match cd.bases with
    | b0 :: rest =>
      let b0' ← match baseCls'? with
        | some (g', p') => pure { b0 with isGlobal := g', basePath := p' }
        | none =>
          let (g', p', _, _) ← substBasePath env b0.isGlobal b0.basePath none
          pure { b0 with isGlobal := g', basePath := p' }
      let rest' ← rest.mapM fun b => do
        let (g', p', _, _) ← substBasePath env b.isGlobal b.basePath none
        pure { b with isGlobal := g', basePath := p' }
      pure (b0' :: rest')
    | [] => pure []
  let inheritBaseCtors' ← cd.inheritBaseCtors.mapM fun (uIsG, uPath) => do
    let (g', p', _, _) ← substBasePath env uIsG uPath none
    pure (g', p')
  -- Pre-shadow nested class/enum/typedef names for class-scope typeAliases
  let preAliasEnv := cd.nestedDecls.foldl (fun acc nd =>
    match nd with
    | .classDecl subCd => acc.shadowType subCd.name
    | .enumDecl ed =>
      match ed.name with | some enm => acc.shadowType enm | none => acc
    | .typedefDecl anm _ => acc.shadowType anm
    | _ => acc) env
  -- Substitute class type aliases sequentially (later aliases may shadow template params)
  let mut clsEnv := preAliasEnv
  let mut aliases' : List (String × QualType) := []
  for (anm, aty) in cd.typeAliases do
    let aty' ← substQualType clsEnv aty
    aliases' := aliases' ++ [(anm, aty')]
    clsEnv := clsEnv.shadowType anm
  -- Restore original template param bindings for nested decl bodies (each nested decl shadows
  -- its own name), while retaining class typeAlias shadowing
  let nestedStartEnv := aliases'.foldl (fun acc (anm, _) => acc.shadowType anm) env
  -- Substitute nested declarations BEFORE static constexprs so nested struct/enum/typedef names
  -- shadow template parameters in `static constexpr` initializers (e.g. `sizeof(T)`)!
  let mut curClsEnv := nestedStartEnv
  let mut nestedDecls' : List CppDecl := []
  for nd in cd.nestedDecls do
    match nd with
    | .classDecl subCd =>
      let shadowed := curClsEnv.shadowType subCd.name
      let subEnv := match curClsEnv.selfClass? with
        | some (outerRaw, outerInst, outerUnion) =>
          let withOuter :=
            if outerRaw != subCd.name then
              { shadowed with
                typeMap := shadowed.typeMap.insert outerRaw
                  (QualType.plain (selfClassTag outerInst outerUnion)) }
            else shadowed
          { withOuter with
            selfClass? := some (subCd.name, outerInst ++ [subCd.name], subCd.isUnion) }
        | none => shadowed
      nestedDecls' := nestedDecls' ++ [.classDecl (← substClassDecl subEnv subCd.name subCd)]
      curClsEnv := curClsEnv.shadowType subCd.name
    | .enumDecl ed =>
      let baseTy'? ← ed.baseTy.mapM (substQualType curClsEnv)
      let items' ← ed.items.mapM fun it => do
        pure { it with val := ← it.val.mapM (substExpr curClsEnv) }
      nestedDecls' := nestedDecls' ++
        [.enumDecl { ed with baseTy := baseTy'?, items := items' }]
      if let some enm := ed.name then
        curClsEnv := curClsEnv.shadowType enm
      if !ed.isScoped then
        for it in ed.items do
          curClsEnv := curClsEnv.shadowVal it.name
    | .typedefDecl anm aty =>
      let aty' ← substQualType curClsEnv aty
      nestedDecls' := nestedDecls' ++ [.typedefDecl anm aty']
      curClsEnv := curClsEnv.shadowType anm
    | other => nestedDecls' := nestedDecls' ++ [other]
  -- Substitute static constexpr members (respecting both class aliases and nested shadowing)
  let mut consts' : List ConstexprDecl := []
  for c in cd.consts do
    let ty' ← substQualType curClsEnv c.ty
    let init' ← substExpr curClsEnv c.init
    consts' := consts' ++ [{ c with ty := ty', init := init' }]
    curClsEnv := curClsEnv.shadowVal c.name
  -- Substitute fields, then shadow member field names BEFORE field defaults and methods
  let fields' ← cd.fields.mapM (substFieldDecl curClsEnv)
  let memberEnv := fields'.foldl (fun acc f =>
    match f.name with | some nm => acc.shadowVal nm | none => acc) curClsEnv
  let fieldDefaults' ← cd.fieldDefaults.mapM fun (nm, e) => do
    pure (nm, ← substExpr memberEnv e)
  let staticAsserts' ← cd.staticAsserts.mapM fun (c, msg) => do
    pure (← substExpr curClsEnv c, msg)
  let fieldNames := fields'.filterMap (·.name)
  let ctors' ← cd.ctors.mapM fun c => do
    let c' ← substCtorDecl memberEnv instLocalName c
    match baseRename? with
    | some (oldNm, newNm) =>
      if fieldNames.contains oldNm then pure c'
      else
        let initsRw := c'.inits.map fun mi =>
          if mi.fieldName == oldNm then { mi with fieldName := newNm } else mi
        pure { c' with inits := initsRw }
    | none => pure c'
  let dtor'? ← cd.dtor.mapM (substDtorDecl memberEnv instLocalName)
  let methods' ← cd.methods.mapM (substMethodDecl memberEnv)
  let tmplMethods' ← cd.templateMethods.mapM fun (mtps, md) => do
    let mut mEnv := memberEnv
    let mut mtps' : List TemplateParam := []
    for tp in mtps do
      match tp with
      | .typeParam nm d? =>
        let d'? ← d?.mapM (substQualType mEnv)
        mtps' := mtps' ++ [.typeParam nm d'?]
        mEnv := mEnv.shadowTemplateParam tp
      | .nonTypeParam ty nm d? =>
        let ty' ← substQualType mEnv ty
        let d'? ← d?.mapM (substExpr mEnv)
        mtps' := mtps' ++ [.nonTypeParam ty' nm d'?]
        mEnv := mEnv.shadowTemplateParam tp
      | .typePackParam nm =>
        mtps' := mtps' ++ [.typePackParam nm]
        mEnv := mEnv.shadowTemplateParam tp
      | .nonTypePackParam ty nm =>
        let ty' ← substQualType mEnv ty
        mtps' := mtps' ++ [.nonTypePackParam ty' nm]
        mEnv := mEnv.shadowTemplateParam tp
    pure (mtps', ← substMethodDecl mEnv md)
  let assignOps' ← cd.assignOps.mapM (substAssignOpDecl memberEnv instLocalName)
  let operators' ← cd.operators.mapM (substOperatorDecl memberEnv)
  pure {
    cd with
    name := instLocalName
    bases := bases'
    baseClass := baseCls'?
    baseTemplateArgs := baseTArgs'?
    inheritBaseCtors := inheritBaseCtors'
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
