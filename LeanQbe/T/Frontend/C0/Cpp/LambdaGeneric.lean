/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
import LeanQbe.T.Frontend.C0.Cpp.AstMap
import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# C++0 Lambda Pre-Analysis, Generic Unification & Stack-Slot Promotion (`Cpp.LambdaGeneric`)

Pure (non-`meta`) helper module imported by `Cpp.LambdaDesugar` providing:
* Pre-Pass-1d environment/state (`PreLocal`, `GenericLambdaInfo`, `LambdaEnv`, `LambdaState`).
* Generic `auto` lambda parameter unification (`unifyAutoParamTy`, `unifyGenericLambdaParamsWith`)
  and pre-Pass-3 type inference (`inferPreType`, `deduceAutoPre`, `deduceBodyReturnType`).
* Implicit capture scanning (`[=]`/`[&]`), lexical by-reference capture pre-scanning
  (`scanByRefCapturedLocals`, `scanByRefCapturedForScope`), and capture rewriting
  (`rewriteCapStmts`).
* 1-element `Expr.stackalloc` slot promotion (`emitScalarSlotPromotion`, `promoteByRefParams`),
  closure capture planning (`buildClosureCaptures`), and closure class registration.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Pre-Pass-1d Lexical Type & Class Lookup Environment -/

public structure PreLocal : Type where
  name : String
  ty : QualType
  isMemBacked : Bool := false
  isLocalStackSlot : Bool := false
  isPromotedRef : Bool := false
  isParam : Bool := false
  holdsLocalStackAddr : Bool := false
  isNonLocalPtr : Bool := false
  captureExpr? : Option CppExpr := none
  deriving Inhabited

public structure GenericLambdaInfo : Type where
  clsNm : String
  isStateless : Bool
  isMutable : Bool
  rawParams : List ParamDecl
  rawRetTy? : Option QualType
  rewrittenBody0 : List CppStmt
  outerCapLocals : List PreLocal
  curNs : List String
  curUsings : ScopeUsings
  origEnclosingClass? : Option (String × Bool) := none
  thisExpr? : Option CppExpr := none
  inStaticMethod : Bool := false
  hasLocalRefCapture : Bool := false
  instantiatedSigs : Std.HashMap String QualType := {}
  deriving Inhabited

public structure LambdaEnv : Type where
  sym : SymbolTable
  clsDecls : Std.HashMap String ClassDecl := {}
  moveOnlyClasses : Std.HashSet String := {}
  genericLambdas : Std.HashMap String GenericLambdaInfo := {}
  curNs : List String := []
  curUsings : ScopeUsings := {}
  enclosingClass? : Option (String × Bool) := none
  origEnclosingClass? : Option (String × Bool) := none
  thisExpr? : Option CppExpr := none
  inStaticMethod : Bool := false
  enclosingRetTy? : Option QualType := none
  locals : List PreLocal := []
  deriving Inhabited

public def LambdaEnv.lookupLocal (env : LambdaEnv) (nm : String) : Option PreLocal :=
  env.locals.find? (·.name == nm)

public def LambdaEnv.pushLocal (env : LambdaEnv) (loc : PreLocal) : LambdaEnv :=
  { env with locals := loc :: env.locals }

public def LambdaEnv.updateLocalStackAddr (env : LambdaEnv) (nm : String)
    (holdsStack isNonLoc : Bool) : LambdaEnv :=
  let rec go : List PreLocal → List PreLocal
    | [] => []
    | l :: rest =>
      if l.name == nm then
        { l with holdsLocalStackAddr := holdsStack, isNonLocalPtr := isNonLoc } :: rest
      else l :: go rest
  { env with locals := go env.locals }

public def LambdaEnv.enclosingRetIsRef (env : LambdaEnv) : Bool :=
  (env.enclosingRetTy?.map (·.isRef)).getD false

public structure LambdaState : Type where
  tuIdx : Nat
  nextId : Nat := 0
  sym : SymbolTable
  clsDecls : Std.HashMap String ClassDecl
  moveOnlyClasses : Std.HashSet String
  localRefClosureClasses : Std.HashSet String := {}
  genericLambdas : Std.HashMap String GenericLambdaInfo := {}
  inProgressGeneric : Std.HashSet (String × String) := {}
  emittedClasses : List ClassDecl := []

public def LambdaEnv.sync (env : LambdaEnv) (st : LambdaState) : LambdaEnv :=
  { env with
    sym := st.sym
    clsDecls := st.clsDecls
    moveOnlyClasses := st.moveOnlyClasses
    genericLambdas := st.genericLambdas }

public abbrev LambdaM := StateT LambdaState (Except String)

public def trySpeculative (act : LambdaM Unit) : LambdaM Unit := fun st =>
  match act.run st with
  | .ok res => .ok res
  | .error _ => .ok ((), st)

private def resolveBaseCanon? (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (b : BaseSpec) : Option String :=
  match resolveClassInScope sym curNs usings b.basePath b.isGlobal with
  | .ok v => v
  | .error _ => none

public partial def lookupPreField? (env : LambdaEnv) (clsCanon : String) (fld : String)
    (fuel : Nat := 16) : Option QualType := do
  if fuel == 0 then none
  else
    let ci ← env.sym.classes.get? clsCanon
    if let some fi := ci.fields.find? (fun f => f.name == fld && f.name != "__base") then
      some fi.ty
    else
      let cd ← env.clsDecls.get? clsCanon
      cd.bases.findSome? fun b =>
        let cUs := (env.sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
        match resolveBaseCanon? env.sym ci.nsPath cUs b with
        | some baseCanon => lookupPreField? env baseCanon fld (fuel - 1)
        | none => none

partial def lookupPreMethods (env : LambdaEnv) (clsCanon : String) (meth : String)
    (fuel : Nat := 16) : List MethodDecl :=
  if fuel == 0 then []
  else match env.clsDecls.get? clsCanon with
    | none => []
    | some cd =>
      let own := cd.methods.filter (·.name == meth)
      if !own.isEmpty then own
      else match env.sym.classes.get? clsCanon with
        | none => []
        | some ci =>
          let cUs := (env.sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
          cd.bases.flatMap fun b =>
            match resolveBaseCanon? env.sym ci.nsPath cUs b with
            | some baseCanon => lookupPreMethods env baseCanon meth (fuel - 1)
            | none => []

def lookupPreMethod? (env : LambdaEnv) (clsCanon : String) (meth : String)
    (fuel : Nat := 16) : Option MethodDecl :=
  (lookupPreMethods env clsCanon meth fuel).head?

public def isMemOnlyPreQualTy (env : LambdaEnv) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .array _ _ => true
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    match env.sym.classes.get? nm with
    | some ci => ci.kind == .memOnly
    | none => false
  | _ => false

public def isScalarSlotPromotableTy (env : LambdaEnv) (qt : QualType) : Bool :=
  if qt.isAnyRef || (isFnRefType? qt).isSome then false
  else match qt.ty with
  | .bool | .int _ _ | .f64 | .ptr _ | .enumTag _ _ | .fnPtr _ _ => true
  | .named [nm] _ => env.sym.enums.contains nm
  | _ => false

public def isClassLikePreTy (env : LambdaEnv) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else if (isFnRefType? qt).isSome then true
  else match qt.ty with
  | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ => true
  | _ => (classNameOfQualType? env.sym qt).isSome

public def expectedCallableParamTys? (targetTy : QualType) : Option (List QualType) :=
  let t := targetTy.stripRef
  match isFnRefType? t with
  | some (_, ps) => some ps
  | none =>
    match t.ty with
    | .fnPtr _ ps => some ps
    | _ => none

def qualTypeHasLocalRefClosure (localRefCls : Std.HashSet String) (sym : SymbolTable)
    (qt : QualType) : Bool :=
  match classNameOfQualType? sym qt.stripRef with
  | some cls => localRefCls.contains cls
  | none => false

partial def isConstTablePreExpr (env : LambdaEnv) : CppExpr → Bool
  | .var nm =>
    env.sym.constTables.contains nm ||
      match resolveFnStemInScope env.sym env.curNs env.curUsings [nm] false with
      | .ok (some stem) => env.sym.constTables.contains stem
      | _ => false
  | .qualVar path isG =>
    match resolveFnStemInScope env.sym env.curNs env.curUsings path isG with
    | .ok (some stem) => env.sym.constTables.contains stem
    | _ => false
  | .index a _ => isConstTablePreExpr env a
  | .field b _ => isConstTablePreExpr env b
  | _ => false

private def localIsInlineStackContainer (loc : PreLocal) : Bool :=
  !loc.isParam && (loc.isLocalStackSlot ||
    match loc.ty.stripRef.ty with
    | .array _ _ | .inplaceVector _ _ => true
    | _ => false)

mutual
  public partial def exprRootsAtLocalStackSlot (env : LambdaEnv) : CppExpr → Bool
    | .var nm =>
      match env.lookupLocal nm with
      | some loc => loc.isLocalStackSlot || localIsInlineStackContainer loc
      | none => false
    | .field b _ => exprRootsAtLocalStackSlot env b
    | .index a _ => exprRootsAtLocalStackSlot env a || exprContainsLocalStackAddr env a
    | .unary .deref (.arrow .thisExpr fld) | .arrow .thisExpr fld =>
      if fld.startsWith "__cap_" then
        let origNm := (fld.drop 6).toString
        match env.lookupLocal origNm with
        | some loc => loc.isLocalStackSlot || loc.holdsLocalStackAddr
        | none => false
      else false
    | .unary .deref p | .arrow p _ => exprContainsLocalStackAddr env p
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      exprRootsAtLocalStackSlot env s
    | _ => false

  public partial def exprContainsLocalStackAddr (env : LambdaEnv) : CppExpr → Bool
    | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _ => false
    | .var nm =>
      match env.lookupLocal nm with
      | some loc =>
        loc.holdsLocalStackAddr || (!loc.isParam && (loc.ty.stripRef.ty matches .array _ _))
      | none => false
    | .unary .addrOf sub =>
      if exprRootsAtLocalStackSlot env sub then true
      else match rootVarOfFieldChain? sub with
        | some nm =>
          match env.lookupLocal nm with
          | some loc => !loc.ty.isRef || loc.isLocalStackSlot
          | none => false
        | none =>
          match sub with
          | .index a _ => exprRootsAtLocalStackSlot env a || exprContainsLocalStackAddr env a
          | .unary .deref p | .arrow p _ => exprContainsLocalStackAddr env p
          | _ => false
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      exprContainsLocalStackAddr env s
    | .binary .add l r => exprContainsLocalStackAddr env l || exprContainsLocalStackAddr env r
    | .binary .sub l r =>
      if exprContainsLocalStackAddr env r then false else exprContainsLocalStackAddr env l
    | .ternary _ t f => exprContainsLocalStackAddr env t || exprContainsLocalStackAddr env f
    | .field b _ => exprContainsLocalStackAddr env b
    | .spanMake _ p _ => exprContainsLocalStackAddr env p
    | .stdCall fn _ args =>
      if fn == "bssl_make_span" || fn == "bssl_make_const_span" then
        args.any fun a => exprRootsAtLocalStackSlot env a || exprContainsLocalStackAddr env a
      else if fn == "cpp0::dyn_cast" then
        args.any (exprContainsLocalStackAddr env)
      else false
    | .methodCall o m _ | .arrowMethodCall o m _ =>
      if m == "data" || m == "MakeSpan" || m == "MakeConstSpan" then
        exprRootsAtLocalStackSlot env o || exprContainsLocalStackAddr env o
      else if m == "subspan" || m == "first" || m == "last" then
        exprContainsLocalStackAddr env o
      else false
    | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v => exprContainsLocalStackAddr env v
    | .tupleLit es | .ctorCall _ es => es.any (exprContainsLocalStackAddr env)
    | _ => false
end

public partial def exprRootsAtPromotedRef? (env : LambdaEnv) : CppExpr → Option String
  | .var nm =>
    match env.lookupLocal nm with
    | some loc => if loc.isPromotedRef then some nm else none
    | none => none
  | .field b _ => exprRootsAtPromotedRef? env b
  | _ => none

public partial def lvalWritesThroughParam (env : LambdaEnv) : CppLVal → Bool
  | .deref p | .arrow p _ | .index p _ =>
    match p with
    | .var nm => (env.lookupLocal nm).map (fun l => l.isParam || l.isNonLocalPtr) |>.getD false
    | .binary .add (.var nm) _ | .binary .sub (.var nm) _ =>
      (env.lookupLocal nm).map (fun l => l.isParam || l.isNonLocalPtr) |>.getD false
    | .thisExpr => true
    | _ => false
  | .dot b _ => lvalWritesThroughParam env b
  | .var nm =>
    match env.lookupLocal nm with
    | some loc => loc.isParam && loc.ty.isRef
    | none => env.origEnclosingClass?.isSome && !env.inStaticMethod && env.thisExpr?.isSome
  | .exprDot _ _ => false

partial def isMoveOnlyQualTy (env : LambdaEnv) (qt : QualType) (fuel : Nat := 8) : Bool :=
  if fuel == 0 || qt.isAnyRef then false
  else match qt.ty with
  | .uniquePtr _ | .boringArray _ => true
  | .structTag [nm] _ | .named [nm] _ =>
    if env.moveOnlyClasses.contains nm then true
    else match env.clsDecls.get? nm with
    | some cd =>
      let hasDelCopy := cd.ctors.any fun c => c.isDeleted && isCopyCtorSig nm c.params
      let hasUserDtorNoCopy :=
        (cd.dtor.map (fun d => !d.isDefaulted) |>.getD false) &&
          !cd.ctors.any (fun c => !c.isDeleted && isCopyCtorSig nm c.params)
      hasDelCopy || hasUserDtorNoCopy ||
        cd.fields.any (fun f => isMoveOnlyQualTy env f.ty (fuel - 1))
    | none => false
  | _ => false

def isLValPreExpr (env : LambdaEnv) : CppExpr → Bool
  | .var nm => (env.lookupLocal nm).isSome
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => isLValPreExpr env b
  | .call [fn] _ _ =>
    match env.sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => (env.sym.fnOverloads.getD fn []).any (·.retTy.isRef)
  | _ => false

public partial def isMemBackedPreExpr (env : LambdaEnv) (e : CppExpr) : Bool :=
  if isConstTableExpr env.sym e || isConstTablePreExpr env e then false
  else match e with
  | .var nm =>
    match env.lookupLocal nm with
    | some loc => loc.isMemBacked
    | none =>
      match env.origEnclosingClass? with
      | some (clsCanon, _) =>
        !env.inStaticMethod && env.thisExpr?.isSome && (lookupPreField? env clsCanon nm).isSome
      | none => false
  | .unary .deref _ | .arrow _ _ => true
  | .index a _ =>
    -- Subscripting a pointer, memory-backed array, or span yields a memory-backed element
    let _ := a
    true
  | .field b _ => isMemBackedPreExpr env b
  | .call [fn] _ _ =>
    match env.sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => (env.sym.fnOverloads.getD fn []).any (·.retTy.isRef)
  | _ => false

/-! ## Generic `auto` Lambda Parameter Unification -/

public def genericParamSigKey (params : List ParamDecl) : String :=
  if params.isEmpty then "__void"
  else String.intercalate "__" (params.map fun p => mangleTypeInj { p.ty with isConst := false })

partial def unifyAutoParamTy (sym : SymbolTable) (curNs : List String)
    (curUsings : ScopeUsings) (paramTy argTy : QualType) : Except String QualType := do
  if !paramTy.hasAuto then
    return ← resolveTypeInScope sym curNs curUsings paramTy
  let av := argTy.stripRef
  match paramTy.ty with
  | .auto =>
    if av.ty == .nullptrTy then
      throw "cannot deduce generic lambda 'auto' parameter from 'nullptr'"
    if av.ty == .void then
      throw "cannot deduce generic lambda 'auto' parameter from 'void'"
    match av.ty with
    | .array el _ => pure { ty := .ptr el, isConst := paramTy.isConst }
    | _ => pure { ty := av.ty, isConst := paramTy.isConst }
  | .ref inner =>
    if inner.ty == .auto then
      if av.ty == .nullptrTy then
        throw "cannot deduce generic lambda 'auto &' parameter from 'nullptr'"
      if av.ty == .void then
        throw "cannot deduce generic lambda 'auto &' parameter from 'void'"
      pure (QualType.plain (.ref { ty := av.ty, isConst := inner.isConst || av.isConst }))
    else if inner.hasAuto then
      let sub ← unifyAutoParamTy sym curNs curUsings inner av
      pure (QualType.plain (.ref { sub with isConst := inner.isConst || sub.isConst }))
    else
      resolveTypeInScope sym curNs curUsings paramTy
  | .ptr inner =>
    if inner.ty == .auto then
      match av.ty with
      | .ptr el | .array el _ =>
        pure { ty := .ptr { el with isConst := inner.isConst || el.isConst },
               isConst := paramTy.isConst }
      | _ =>
        throw s!"cannot deduce generic lambda 'auto *' parameter from '{ppQualType argTy}'"
    else if inner.hasAuto then
      match av.ty with
      | .ptr el | .array el _ =>
        let sub ← unifyAutoParamTy sym curNs curUsings inner el
        pure { ty := .ptr { sub with isConst := inner.isConst || sub.isConst },
               isConst := paramTy.isConst }
      | _ =>
        throw s!"cannot deduce generic lambda 'auto *' parameter from '{ppQualType argTy}'"
    else
      resolveTypeInScope sym curNs curUsings paramTy
  | _ =>
    throw s!"unsupported 'auto' pattern '{ppQualType paramTy}' in generic lambda parameter"

public def unifyGenericLambdaParamsWith
    (inferFn : LambdaEnv → CppExpr → Except String QualType)
    (env : LambdaEnv) (info : GenericLambdaInfo) (argTys : List QualType)
    (allowDefaults : Bool := true) : Except String (List ParamDecl) := do
  let nRaw := info.rawParams.length
  if argTys.length > nRaw then
    throw s!"too many arguments to generic lambda: expected at most {nRaw}, got {argTys.length}"
  if !allowDefaults && argTys.length != nRaw then
    throw s!"generic lambda arity mismatch: expected {nRaw} parameter(s), got {argTys.length}"
  let defEnv : LambdaEnv := {
    env with
    curNs := if env.curNs.isEmpty then info.curNs else env.curNs
    curUsings := info.curUsings.merge env.curUsings
  }
  let mut out : List ParamDecl := []
  for idx in [:nRaw] do
    let p := info.rawParams[idx]!
    if idx < argTys.length then
      let cty ← unifyAutoParamTy env.sym info.curNs info.curUsings p.ty argTys[idx]!
      let keepDef? : Option CppExpr :=
        match p.defaultVal with
        | none => none
        | some de =>
          if !p.ty.hasAuto then some de
          else match inferFn defEnv de with
            | .ok defTy =>
              match unifyAutoParamTy env.sym info.curNs info.curUsings p.ty defTy with
              | .ok dCty =>
                if { dCty with isConst := false } == { cty with isConst := false } then some de
                else none
              | .error _ => none
            | .error _ => none
      out := out ++ [{ p with ty := cty, defaultVal := keepDef? }]
    else
      let some defE := p.defaultVal
        | throw s!"too few arguments to generic lambda: expected {nRaw}, got {argTys.length}"
      let cty ←
        if p.ty.hasAuto then
          let defTy ← inferFn defEnv defE
          unifyAutoParamTy env.sym info.curNs info.curUsings p.ty defTy
        else
          resolveTypeInScope env.sym info.curNs info.curUsings p.ty
      out := out ++ [{ p with ty := cty }]
  pure out

/-! ## Lightweight Pre-Pass-3 Type Inference (Captures, `auto`, & Return Deduction) -/

private def cppTyOfIntLit (v : Int) (suf : IntSuffix) (isDec : Bool) : CppType :=
  match intLitType v suf isDec with
  | .bool => .bool
  | .int s w => .int s w
  | .f64 => .f64
  | _ => CppType.i32

private def promoteIntPre : CppType → CppType
  | .bool => CppType.i32
  | .int s w => if w < 32 then CppType.i32 else .int s w
  | t => t

private def usualArithPre (sym : SymbolTable) (a0 b0 : CppType) : CppType :=
  let unwrap (t : CppType) : CppType :=
    match t with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with
      | some ei => if ei.isScoped then t else ei.baseTy.ty
      | none => t
    | _ => t
  let a := promoteIntPre (unwrap a0)
  let b := promoteIntPre (unwrap b0)
  if a == .f64 || b == .f64 then .f64
  else match a, b with
  | .int s1 n1, .int s2 n2 =>
    if s1 == s2 then .int s1 (Nat.max n1 n2)
    else if !s1 && n1 >= n2 then a
    else if !s2 && n2 >= n1 then b
    else if s1 && n1 > n2 then a
    else b
  | _, _ => a

private def inferGenericLambdaCallRetWith
    (inferFn : LambdaEnv → CppExpr → Except String QualType)
    (env : LambdaEnv) (cls : String) (args : List CppExpr) : Except String QualType := do
  let some info := env.genericLambdas.get? cls
    | throw s!"internal error: missing generic lambda info for '{cls}'"
  let argTys ← args.mapM (inferFn env)
  let concreteParams ← unifyGenericLambdaParamsWith inferFn env info argTys
  let paramKey := genericParamSigKey concreteParams
  if let some rt := info.instantiatedSigs.get? paramKey then
    return rt
  if let some rawRt := info.rawRetTy? then
    return ← resolveTypeInScope env.sym info.curNs info.curUsings rawRt
  match info.instantiatedSigs.toList with
  | [(_, rt)] => pure rt
  | _ => throw s!"cannot infer return type of uninstantiated generic lambda '{cls}'"

public def resolveClsRetTy (env : LambdaEnv) (cls : String) (rt : QualType) :
    Except String QualType :=
  let cCi := env.sym.classes.get? cls
  let cNs := cCi.map (·.nsPath) |>.getD []
  let cUs := (env.sym.activeUsings cNs).merge
    { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
  resolveTypeInScope env.sym cNs cUs rt

private def inferPreMethodCallWith
    (inferFn : LambdaEnv → CppExpr → Except String QualType)
    (env : LambdaEnv) (recvTy : QualType) (meth : String) (args : List CppExpr) :
    Except String QualType := do
  match recvTy.ty with
  | .optional el =>
    match meth with
    | "has_value" => pure (QualType.plain .bool)
    | "value" | "value_unchecked" | "value_or" => pure { el with isConst := false }
    | _ => throw s!"unknown optional method '{meth}'"
  | .expected okT erT =>
    match meth with
    | "is_ok" | "has_value" | "is_err" => pure (QualType.plain .bool)
    | "value" | "value_unchecked" | "value_or" => pure { okT with isConst := false }
    | "error" | "error_unchecked" => pure { erT with isConst := false }
    | _ => throw s!"unknown expected method '{meth}'"
  | .span el =>
    match meth with
    | "data" => pure (QualType.plain (.ptr el))
    | "size" => pure (QualType.plain CppType.u64)
    | "empty" => pure (QualType.plain .bool)
    | "at" => pure el
    | "subspan" | "first" | "last" => pure (QualType.plain (.span el))
    | _ => throw s!"unknown span method '{meth}'"
  | .uniquePtr el =>
    match meth with
    | "get" | "release" => pure (QualType.plain (.ptr el))
    | "reset" => pure (QualType.plain .void)
    | _ => throw s!"unknown UniquePtr method '{meth}'"
  | .boringArray el =>
    match meth with
    | "data" => pure (QualType.plain (.ptr { el with isConst := recvTy.isConst || el.isConst }))
    | "size" => pure (QualType.plain CppType.u64)
    | "empty" | "init" | "copy_from" => pure (QualType.plain .bool)
    | "MakeSpan" =>
      pure (QualType.plain (.span { el with isConst := recvTy.isConst || el.isConst }))
    | "MakeConstSpan" => pure (QualType.plain (.span { el with isConst := true }))
    | _ => throw s!"unknown Array method '{meth}'"
  | .inplaceVector el _ =>
    match meth with
    | "data" => pure (QualType.plain (.ptr { el with isConst := recvTy.isConst || el.isConst }))
    | "size" | "capacity" => pure (QualType.plain CppType.u64)
    | "empty" | "TryPushBack" | "try_push_back" => pure (QualType.plain .bool)
    | "clear" | "PopBack" | "pop_back" => pure (QualType.plain .void)
    | "MakeSpan" =>
      pure (QualType.plain (.span { el with isConst := recvTy.isConst || el.isConst }))
    | "MakeConstSpan" => pure (QualType.plain (.span { el with isConst := true }))
    | _ => throw s!"unknown InplaceVector method '{meth}'"
  | _ =>
    if let some cls := classNameOfQualType? env.sym recvTy then
      if let some md := lookupPreMethod? env cls meth then
        return ← resolveClsRetTy env cls md.retTy
      if let some fty := lookupPreField? env cls meth then
        let rf ← resolveClsRetTy env cls fty
        match rf.stripRef.ty with
        | .fnPtr rt _ => return rt
        | _ =>
          if let some fCls := classNameOfQualType? env.sym rf.stripRef then
            if env.genericLambdas.contains fCls then
              return ← inferGenericLambdaCallRetWith inferFn env fCls args
            if let some callMd := lookupPreMethod? env fCls "__op_call" then
              return ← resolveClsRetTy env fCls callMd.retTy
    throw s!"cannot resolve method '{meth}' on '{ppQualType recvTy}'"

public partial def inferPreType (env : LambdaEnv) (e : CppExpr) : Except String QualType := do
  let resTy (qt : QualType) : Except String QualType :=
    resolveTypeInScope env.sym env.curNs env.curUsings qt
  match e with
  | .intLit v suf isDec => pure (QualType.plain (cppTyOfIntLit v suf isDec))
  | .floatLit _ => pure (QualType.plain .f64)
  | .boolLit _ => pure (QualType.plain .bool)
  | .nullptr => pure (QualType.plain .nullptrTy)
  | .thisExpr =>
    match env.enclosingClass? with
    | some (cls, isC) =>
      if env.inStaticMethod && env.enclosingClass? == env.origEnclosingClass? then
        throw "'this' is not available inside a static member function"
      pure (QualType.plain (.ptr { ty := .structTag [cls] false, isConst := isC }))
    | none => throw "'this' is only valid inside a non-static member function"
  | .var nm =>
    if let some loc := env.lookupLocal nm then
      return loc.ty
    if let some (ctxNm, ctxTy) := env.sym.contextParam then
      if nm == ctxNm then
        return ctxTy
    if let some (cls, isC) := env.enclosingClass? then
      if !(env.inStaticMethod && env.enclosingClass? == env.origEnclosingClass?) then
        if let some fty := lookupPreField? env cls nm then
          let rf ← resTy fty
          return { rf with isConst := isC || rf.isConst }
      if let some ci := env.sym.classes.get? cls then
        if let some (cty, _) := ci.consts.get? nm then
          return cty
    if let some (cls, isC) := env.origEnclosingClass? then
      if !env.inStaticMethod && env.thisExpr?.isSome then
        if let some fty := lookupPreField? env cls nm then
          let rf ← resolveClsRetTy env cls fty
          return { rf with isConst := isC || rf.isConst }
      if let some ci := env.sym.classes.get? cls then
        if let some (cty, _) := ci.consts.get? nm then
          return cty
    if let some (cty, _) ← resolveConstInScope env.sym env.curNs env.curUsings [nm] false then
      return cty
    if let some stem ← resolveFnStemInScope env.sym env.curNs env.curUsings [nm] false then
      if let some (elemTy, len) := env.sym.constTables.get? stem then
        return QualType.mkConst (.array { elemTy with isConst := true } (some len))
      if let [fi] := env.sym.fnOverloads.getD stem [] then
        let ps := fi.params.map fun p =>
          match p.ty.ty with
          | .array el _ => QualType.plain (.ptr el)
          | _ => if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
        let rt := if fi.retTy.isAnyRef then fi.retTy else { fi.retTy with isConst := false }
        return QualType.plain (.fnPtr rt ps)
    throw s!"unbound identifier '{nm}'"
  | .qualVar path isG =>
    if let some (cty, _) ← resolveConstInScope env.sym env.curNs env.curUsings path isG then
      return cty
    if let some stem ← resolveFnStemInScope env.sym env.curNs env.curUsings path isG then
      if let some (elemTy, len) := env.sym.constTables.get? stem then
        return QualType.mkConst (.array { elemTy with isConst := true } (some len))
      if let [fi] := env.sym.fnOverloads.getD stem [] then
        let ps := fi.params.map fun p =>
          if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
        let rt := if fi.retTy.isAnyRef then fi.retTy else { fi.retTy with isConst := false }
        return QualType.plain (.fnPtr rt ps)
    if path.length >= 2 then
      if let some clsCanon ←
          resolveClassInScope env.sym env.curNs env.curUsings path.dropLast isG then
        if let some md := lookupPreMethod? env clsCanon path.getLast! then
          if md.isStatic then
            let cCi := env.sym.classes.get? clsCanon
            let cNs := cCi.map (·.nsPath) |>.getD []
            let cUs := (env.sym.activeUsings cNs).merge
              { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
            let rt ← resolveTypeInScope env.sym cNs cUs md.retTy
            let ps ← md.params.mapM fun p => resolveTypeInScope env.sym cNs cUs p.ty
            return QualType.plain (.fnPtr { rt with isConst := false }
              (ps.map fun p => if p.isAnyRef then p else { p with isConst := false }))
    throw s!"unbound qualified identifier '{String.intercalate "::" path}'"
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => resTy ty
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => pure (QualType.plain CppType.u64)
  | .stdMove sub => do pure (← inferPreType env sub).stripRef
  | .unary op sub =>
    let ts ← inferPreType env sub
    let sv := ts.stripRef
    match op with
    | .deref =>
      match sv.ty with
      | .ptr inner | .uniquePtr inner => pure inner
      | .fnPtr _ _ => pure sv
      | _ => throw s!"cannot dereference non-pointer type '{ppQualType ts}'"
    | .addrOf =>
      if sv.ty matches .fnPtr _ _ then pure sv
      else pure (QualType.plain (.ptr sv))
    | .lognot => pure (QualType.plain .bool)
    | .pos =>
      if let some cls := classNameOfQualType? env.sym sv then
        if let some md := lookupPreMethod? env cls "__invoke" then
          let ps := md.params.map fun p =>
            if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
          return QualType.plain (.fnPtr md.retTy ps)
      pure (QualType.plain (if sv.ty == .f64 then .f64 else promoteIntPre sv.ty))
    | .neg | .bitnot =>
      pure (QualType.plain (if sv.ty == .f64 then .f64 else promoteIntPre sv.ty))
  | .binary op l r =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => pure (QualType.plain .bool)
    | .shl | .shr =>
      let tl ← inferPreType env l
      pure (QualType.plain (promoteIntPre tl.stripRef.ty))
    | .add =>
      let tl ← inferPreType env l
      let tr ← inferPreType env r
      match tl.stripRef.ty, tr.stripRef.ty with
      | .ptr _, _ => pure tl.stripRef
      | _, .ptr _ => pure tr.stripRef
      | a, b => pure (QualType.plain (usualArithPre env.sym a b))
    | .sub =>
      let tl ← inferPreType env l
      let tr ← inferPreType env r
      match tl.stripRef.ty, tr.stripRef.ty with
      | .ptr _, .ptr _ => pure (QualType.plain CppType.i64)
      | .ptr _, _ => pure tl.stripRef
      | a, b => pure (QualType.plain (usualArithPre env.sym a b))
    | _ =>
      let tl ← inferPreType env l
      let tr ← inferPreType env r
      pure (QualType.plain (usualArithPre env.sym tl.stripRef.ty tr.stripRef.ty))
  | .ternary _ t f =>
    let tt ← inferPreType env t
    let tf ← inferPreType env f
    let t1 := tt.stripRef
    let t2 := tf.stripRef
    if t1.ty == .nullptrTy then pure t2
    else if t2.ty == .nullptrTy then pure t1
    else if let (some c1, some c2) :=
        (classNameOfQualType? env.sym t1, classNameOfQualType? env.sym t2) then
      if c1 != c2 then
        if let (some m1, some m2) := (lookupPreMethod? env c1 "__invoke",
            lookupPreMethod? env c2 "__invoke") then
          let _ := m2
          let ps := m1.params.map fun p =>
            if p.ty.isAnyRef then p.ty else { p.ty with isConst := false }
          return QualType.plain (.fnPtr m1.retTy ps)
      pure t1
    else pure t1
  | .field b fld =>
    let tb ← inferPreType env b
    let bv := tb.stripRef
    if let some cls := classNameOfQualType? env.sym bv then
      if let some fty := lookupPreField? env cls fld then
        let rf ← resTy fty
        return { rf with isConst := bv.isConst || rf.isConst }
    throw s!"cannot resolve field '.{fld}' on '{ppQualType tb}'"
  | .arrow p fld =>
    let tp ← inferPreType env p
    let inner ← match tp.stripRef.ty with
      | .ptr inn | .uniquePtr inn => pure inn
      | _ => throw s!"'->{fld}' requires pointer type, got '{ppQualType tp}'"
    if let some cls := classNameOfQualType? env.sym inner then
      if let some fty := lookupPreField? env cls fld then
        let rf ← resTy fty
        return { rf with isConst := inner.isConst || rf.isConst }
    throw s!"cannot resolve field '->{fld}' on '{ppQualType tp}'"
  | .index a _ =>
    let ta ← inferPreType env a
    let av := ta.stripRef
    match av.ty with
    | .ptr el | .array el _ | .span el => pure el
    | .boringArray el | .inplaceVector el _ => pure { el with isConst := av.isConst || el.isConst }
    | _ =>
      if let some cls := classNameOfQualType? env.sym av then
        if let some cd := env.clsDecls.get? cls then
          if let some od := cd.operators.find? (·.op == .index) then
            return ← resTy od.retTy
      throw s!"cannot index type '{ppQualType ta}'"
  | .ctorCall ty _ => do
    let rty ← resTy ty
    pure { rty with isConst := false }
  | .optSome (some el) _ | .optNone (some el) => do
    pure (QualType.plain (.optional (← resTy el)))
  | .optSome none v => do
    let tv ← inferPreType env v
    pure (QualType.plain (.optional { tv.stripRef with isConst := false }))
  | .optNone none => pure (QualType.plain .nullptrTy)
  | .expOk (some okT) (some erT) _ | .expErr (some okT) (some erT) _ => do
    pure (QualType.plain (.expected (← resTy okT) (← resTy erT)))
  | .spanMake (some el) _ _ => do
    pure (QualType.plain (.span (← resTy el)))
  | .spanMake none p _ => do
    let tp ← inferPreType env p
    match tp.stripRef.ty with
    | .ptr el | .array el _ => pure (QualType.plain (.span el))
    | _ => throw "cannot infer span element type"
  | .tupleLit es => do
    pure (QualType.plain (.tuple (← es.mapM (inferPreType env))))
  | .stdCall fn tyArgs args =>
    match fn with
    | "bssl_make_unique" =>
      let [el] := tyArgs | throw "MakeUnique expects 1 type argument"
      pure (QualType.plain (.uniquePtr (← resTy el)))
    | "bssl_make_span" | "bssl_make_const_span" =>
      let isC := fn == "bssl_make_const_span"
      match tyArgs with
      | [el] =>
        let rEl ← resTy el
        pure (QualType.plain (.span { rEl with isConst := isC || rEl.isConst }))
      | _ =>
        let a0 ← match args.head? with
          | some a => inferPreType env a
          | none => throw "MakeSpan requires arguments"
        match a0.stripRef.ty with
        | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ =>
          let effC := isC || a0.stripRef.isConst || el.isConst
          pure (QualType.plain (.span { el with isConst := effC }))
        | _ => throw "cannot infer MakeSpan element type"
    | "min" | "max" | "clamp" =>
      match tyArgs with
      | [el] => do pure { (← resTy el) with isConst := false }
      | _ =>
        match args.head? with
        | some a => do pure { (← inferPreType env a).stripRef with isConst := false }
        | none => throw s!"std::{fn} expects arguments"
    | "find" => pure (QualType.plain (.optional (QualType.plain CppType.u64)))
    | "cpp0::is_a" => pure (QualType.plain .bool)
    | "cpp0::dyn_cast" =>
      let [sub] := tyArgs | throw "cpp0::dyn_cast expects 1 type argument"
      let rSub ← resTy sub
      let p0 ← match args.head? with | some a => inferPreType env a | none => pure rSub
      let srcC := match p0.stripRef.ty with | .ptr inn => inn.isConst | _ => false
      pure (QualType.plain (.ptr { rSub with isConst := srcC || rSub.isConst }))
    | "cpp0::destroy" => pure (QualType.plain .void)
    | _ => throw s!"unknown std utility '{fn}'"
  | .methodCall obj meth args | .arrowMethodCall obj meth args =>
    let isArr := e matches .arrowMethodCall _ _ _
    let to ← inferPreType env obj
    let recvTy ←
      if isArr then
        match to.stripRef.ty with
        | .ptr inn | .uniquePtr inn => pure inn
        | _ => throw s!"'->{meth}' on non-pointer '{ppQualType to}'"
      else pure to.stripRef
    inferPreMethodCallWith inferPreType env recvTy meth args
  | .callExpr callee args =>
    let tc ← inferPreType env callee
    match tc.stripRef.ty with
    | .fnPtr rt _ => pure rt
    | _ =>
      if let some cls := classNameOfQualType? env.sym tc.stripRef then
        if env.genericLambdas.contains cls then
          return ← inferGenericLambdaCallRetWith inferPreType env cls args
        if let some md := lookupPreMethod? env cls "__op_call" then
          return ← resolveClsRetTy env cls md.retTy
      throw s!"expression of type '{ppQualType tc}' is not callable"
  | .call fnPath isG args =>
    if !isG && fnPath.length == 1 then
      let nm := fnPath.head!
      if let some loc := env.lookupLocal nm then
        match loc.ty.stripRef.ty with
        | .fnPtr rt _ => return rt
        | _ =>
          if let some cls := classNameOfQualType? env.sym loc.ty.stripRef then
            if env.genericLambdas.contains cls then
              return ← inferGenericLambdaCallRetWith inferPreType env cls args
            if let some md := lookupPreMethod? env cls "__op_call" then
              return ← resolveClsRetTy env cls md.retTy
      match nm with
      | "c0_rotl32" | "c0_rotr32" | "c0_clz32" | "c0_ctz32" | "c0_popcnt32" =>
        return QualType.plain CppType.u32
      | "c0_rotl64" | "c0_rotr64" | "c0_clz64" | "c0_ctz64" | "c0_popcnt64"
      | "c0_f64_to_bits" | "c0_f64_to_u64_sat" => return QualType.plain CppType.u64
      | "c0_bits_to_f64" | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
      | "c0_f64_min" | "c0_f64_max" => return QualType.plain .f64
      | "c0_prefetch0" | "c0_prefetch1" => return QualType.plain .void
      | _ => pure ()
    if let some clsCanon ← resolveClassInScope env.sym env.curNs env.curUsings fnPath isG then
      return QualType.plain (.structTag [clsCanon] false)
    if fnPath.length >= 2 then
      if let some clsCanon ←
          resolveClassInScope env.sym env.curNs env.curUsings fnPath.dropLast isG then
        let mNm := fnPath.getLast!
        if mNm == "init" || mNm == "destroy" then
          return QualType.plain .void
        if let some md := lookupPreMethod? env clsCanon mNm then
          return ← resolveClsRetTy env clsCanon md.retTy
    if !isG && fnPath.length == 1 then
      let mNm := fnPath.head!
      for enc? in [env.enclosingClass?, env.origEnclosingClass?] do
        if let some (clsCanon, _) := enc? then
          if let some md := lookupPreMethod? env clsCanon mNm then
            return ← resolveClsRetTy env clsCanon md.retTy
          if let some fty := lookupPreField? env clsCanon mNm then
            let rf ← resolveClsRetTy env clsCanon fty
            match rf.stripRef.ty with
            | .fnPtr rt _ => return rt
            | _ =>
              if let some fCls := classNameOfQualType? env.sym rf.stripRef then
                if env.genericLambdas.contains fCls then
                  return ← inferGenericLambdaCallRetWith inferPreType env fCls args
                if let some callMd := lookupPreMethod? env fCls "__op_call" then
                  return ← resolveClsRetTy env fCls callMd.retTy
    if let some stem ← resolveFnStemInScope env.sym env.curNs env.curUsings fnPath isG then
      if let some fi := (env.sym.fnOverloads.getD stem []).head? then
        return fi.retTy
      if let some fi := env.sym.fnByMangled.get? stem then
        return fi.retTy
    throw s!"cannot resolve return type of call '{String.intercalate "::" fnPath}'"
  | _ =>
    throw "internal error: unexpected unlowered expression during lambda type inference"

public def deduceAutoPre (env : LambdaEnv) (declTy : QualType) (initE : CppExpr) :
    Except String QualType := do
  let ti ← inferPreType env initE
  if ti.ty == .nullptrTy then
    throw "cannot deduce 'auto' from 'nullptr': ambiguous pointer type"
  if ti.ty == .void then
    throw "cannot deduce 'auto' from 'void' expression"
  let iv := ti.stripRef
  match declTy.ty with
  | .auto => pure { ty := iv.ty, isConst := declTy.isConst }
  | .ref inner =>
    if inner.ty == .auto then
      pure (QualType.plain (.ref { ty := iv.ty, isConst := inner.isConst || iv.isConst }))
    else pure declTy
  | .ptr inner =>
    if inner.ty == .auto then
      match iv.ty with
      | .ptr pEl | .array pEl _ =>
        pure { ty := .ptr { pEl with isConst := inner.isConst || pEl.isConst },
               isConst := declTy.isConst }
      | _ => throw s!"cannot deduce 'auto *' from '{ppQualType ti}'"
    else pure declTy
  | _ => pure declTy

public def inferPreLValType? (env : LambdaEnv) (lv : CppLVal) : Option QualType :=
  (inferPreType env (cppLValToExpr lv)).toOption

public partial def exprIsLocalRefClosure (env : LambdaEnv) (localRefCls : Std.HashSet String)
    (e : CppExpr) : Bool :=
  if localRefCls.isEmpty then false
  else
    let directHit := match inferPreType env e with
      | .ok qt => qualTypeHasLocalRefClosure localRefCls env.sym qt
      | .error _ => false
    if directHit then true
    else match e with
      | .stdMove sub => exprIsLocalRefClosure env localRefCls sub
      | .ternary _ t f =>
        exprIsLocalRefClosure env localRefCls t || exprIsLocalRefClosure env localRefCls f
      | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v =>
        exprIsLocalRefClosure env localRefCls v
      | .tupleLit es | .ctorCall _ es => es.any (exprIsLocalRefClosure env localRefCls)
      | _ => false

/-! ## Implicit Capture Scanning (`[=]` / `[&]`), By-Ref Pre-Scanner & Capture Rewriting -/

public structure ImplicitScan : Type where
  vars : List String := []
  seen : Std.HashSet String := {}
  needsThis : Bool := false

private def ImplicitScan.addVar (sc : ImplicitScan) (nm : String) : ImplicitScan :=
  if sc.seen.contains nm then sc
  else { sc with vars := sc.vars ++ [nm], seen := sc.seen.insert nm }

private def checkFreeIdentForImplicit (env : LambdaEnv) (bound : Std.HashSet String)
    (nm : String) (isCallCallee : Bool) (sc : ImplicitScan) : ImplicitScan :=
  if bound.contains nm then sc
  else if (env.lookupLocal nm).isSome then sc.addVar nm
  else match env.origEnclosingClass? with
    | some (clsCanon, _) =>
      if env.inStaticMethod || env.thisExpr?.isNone then sc
      else
        let isClsConst := ((env.sym.classes.get? clsCanon).bind (·.consts.get? nm)).isSome
        if isClsConst then sc
        else if (lookupPreField? env clsCanon nm).isSome then
          { sc with needsThis := true }
        else if isCallCallee then
          match lookupPreMethod? env clsCanon nm with
          | some md => if md.isStatic then sc else { sc with needsThis := true }
          | none => sc
        else sc
    | none => sc

mutual
  private partial def scanImplicitExpr (env : LambdaEnv) (bound : Std.HashSet String)
      (e : CppExpr) (sc : ImplicitScan) : ImplicitScan :=
    match e with
    | .thisExpr => { sc with needsThis := true }
    | .var nm => checkFreeIdentForImplicit env bound nm false sc
    | .call [nm] false args =>
      let sc1 := checkFreeIdentForImplicit env bound nm true sc
      args.foldl (fun acc a => scanImplicitExpr env bound a acc) sc1
    | .lambda innerDefCap innerCaps innerPs _ _ innerBody =>
      let sc1 := innerCaps.foldl (fun acc c => match c with
        | .byVal nm | .byRef nm => checkFreeIdentForImplicit env bound nm false acc
        | .thisCap => { acc with needsThis := true }
        | .initVal _ ie | .initRef _ ie => scanImplicitExpr env bound ie acc) sc
      let sc2 := innerPs.foldl (fun acc p => match p.defaultVal with
        | some de => scanImplicitExpr env bound de acc
        | none => acc) sc1
      if innerDefCap == .none then sc2
      else
        let innerBnd1 := innerPs.foldl (fun b p => match p.name with
          | some nm => b.insert nm | none => b) bound
        let innerBnd2 := innerCaps.foldl (fun b c => match c with
          | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => b.insert nm
          | .thisCap => b) innerBnd1
        (scanImplicitStmtList env innerBnd2 innerBody sc2).1
    | other => AstMap.foldExprChildren (fun acc a => scanImplicitExpr env bound a acc) sc other

  private partial def scanImplicitLVal (env : LambdaEnv) (bound : Std.HashSet String)
      (lv : CppLVal) (sc : ImplicitScan) : ImplicitScan :=
    match lv with
    | .var nm => checkFreeIdentForImplicit env bound nm false sc
    | .dot b _ => scanImplicitLVal env bound b sc
    | other => AstMap.foldLValExprs (fun acc a => scanImplicitExpr env bound a acc) sc other

  private partial def scanImplicitStmtList (env : LambdaEnv) (bound0 : Std.HashSet String)
      (ss : List CppStmt) (sc0 : ImplicitScan) : ImplicitScan × Std.HashSet String :=
    ss.foldl (fun (sc, bnd) s => scanImplicitStmt env bnd s sc) (sc0, bound0)

  private partial def scanImplicitStmt (env : LambdaEnv) (bound : Std.HashSet String)
      (s : CppStmt) (sc : ImplicitScan) : ImplicitScan × Std.HashSet String :=
    let sc0 := match s with
      | .callStmt _ [nm] false _ => checkFreeIdentForImplicit env bound nm true sc
      | _ => sc
    AstMap.foldStmtScoped
      (fun b acc e => scanImplicitExpr env b e acc)
      (fun b acc lv => scanImplicitLVal env b lv acc)
      (fun b acc st => scanImplicitStmt env b st acc)
      (fun b acc ss => scanImplicitStmtList env b ss acc)
      bound sc0 s
end

public def scanImplicitStmts (env : LambdaEnv) (bound0 : Std.HashSet String)
    (ss : List CppStmt) (sc0 : ImplicitScan) : ImplicitScan × Std.HashSet String :=
  scanImplicitStmtList env bound0 ss sc0

mutual
  private partial def scanFreeVarsExpr (bound : Std.HashSet String)
      (acc : Std.HashSet String) (e : CppExpr) : Std.HashSet String :=
    match e with
    | .var nm => if bound.contains nm then acc else acc.insert nm
    | .call [nm] false args =>
      let acc1 := if bound.contains nm then acc else acc.insert nm
      args.foldl (scanFreeVarsExpr bound) acc1
    | .lambda innerDefCap innerCaps innerPs _ _ innerBody =>
      let acc1 := innerCaps.foldl (fun a c => match c with
        | .byVal nm | .byRef nm => if bound.contains nm then a else a.insert nm
        | .thisCap => a
        | .initVal _ ie | .initRef _ ie => scanFreeVarsExpr bound a ie) acc
      let acc2 := innerPs.foldl (fun a p => match p.defaultVal with
        | some de => scanFreeVarsExpr bound a de
        | none => a) acc1
      if innerDefCap == .none then acc2
      else
        let bnd1 := innerPs.foldl (fun b p => match p.name with
          | some nm => b.insert nm | none => b) bound
        let bnd2 := innerCaps.foldl (fun b c => match c with
          | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => b.insert nm
          | .thisCap => b) bnd1
        (scanFreeVarsStmtList bnd2 acc2 innerBody).1
    | other => AstMap.foldExprChildren (scanFreeVarsExpr bound) acc other

  private partial def scanFreeVarsLVal (bound : Std.HashSet String)
      (acc : Std.HashSet String) (lv : CppLVal) : Std.HashSet String :=
    match lv with
    | .var nm => if bound.contains nm then acc else acc.insert nm
    | .dot b _ => scanFreeVarsLVal bound acc b
    | other => AstMap.foldLValExprs (scanFreeVarsExpr bound) acc other

  private partial def scanFreeVarsStmtList (bound : Std.HashSet String)
      (acc : Std.HashSet String) (ss : List CppStmt) :
      Std.HashSet String × Std.HashSet String :=
    ss.foldl (fun (a, b) s => scanFreeVarsStmt b a s) (acc, bound)

  private partial def scanFreeVarsStmt (bound : Std.HashSet String)
      (acc : Std.HashSet String) (s : CppStmt) :
      Std.HashSet String × Std.HashSet String :=
    let acc0 := match s with
      | .callStmt _ [nm] false _ => if bound.contains nm then acc else acc.insert nm
      | _ => acc
    AstMap.foldStmtScoped scanFreeVarsExpr scanFreeVarsLVal scanFreeVarsStmt
      scanFreeVarsStmtList bound acc0 s
end

mutual
  private partial def scanByRefCapturedInExpr (shadowed : Std.HashSet String)
      (acc : Std.HashSet String) (e : CppExpr) : Std.HashSet String :=
    match e with
    | .lambda defCap caps ps _ _ body =>
      let acc1 := caps.foldl (fun a c => match c with
        | .byRef nm => if shadowed.contains nm then a else a.insert nm
        | .initRef _ ie =>
          let a0 := match rootVarOfFieldChain? ie with
            | some root => if shadowed.contains root then a else a.insert root
            | none => a
          scanByRefCapturedInExpr shadowed a0 ie
        | .initVal _ ie => scanByRefCapturedInExpr shadowed a ie
        | .byVal _ | .thisCap => a) acc
      let acc2 := ps.foldl (fun a p => match p.defaultVal with
        | some de => scanByRefCapturedInExpr shadowed a de
        | none => a) acc1
      if defCap == .byRef then
        let lamBnd1 := ps.foldl (fun b p => match p.name with
          | some nm => b.insert nm | none => b) shadowed
        let lamBnd2 := caps.foldl (fun b c => match c with
          | .byVal nm | .byRef nm | .initVal nm _ | .initRef nm _ => b.insert nm
          | .thisCap => b) lamBnd1
        (scanFreeVarsStmtList lamBnd2 acc2 body).1
      else acc2
    | other => AstMap.foldExprChildren (scanByRefCapturedInExpr shadowed) acc other

  private partial def scanByRefCapturedInLVal (shadowed : Std.HashSet String)
      (acc : Std.HashSet String) (lv : CppLVal) : Std.HashSet String :=
    AstMap.foldLValExprs (scanByRefCapturedInExpr shadowed) acc lv

  private partial def scanByRefCapturedInStmtList (isTop : Bool) (shadowed : Std.HashSet String)
      (acc : Std.HashSet String) (ss : List CppStmt) :
      Std.HashSet String × Std.HashSet String :=
    ss.foldl (fun (a, sh) s => scanByRefCapturedInStmt isTop sh a s) (acc, shadowed)

  private partial def scanByRefCapturedInStmt (isTop : Bool) (shadowed : Std.HashSet String)
      (acc : Std.HashSet String) (s : CppStmt) :
      Std.HashSet String × Std.HashSet String :=
    let (a', sh') :=
      AstMap.foldStmtScoped scanByRefCapturedInExpr scanByRefCapturedInLVal
        (scanByRefCapturedInStmt false) (scanByRefCapturedInStmtList false) shadowed acc s
    if isTop then (a', shadowed) else (a', sh')
end

public def scanByRefCapturedLocals (ss : List CppStmt) : Std.HashSet String :=
  (scanByRefCapturedInStmtList true {} {} ss).1

public def scanByRefCapturedForScope (i? : Option CppStmt) (c? : Option CppExpr)
    (st? : Option CppStmt) (b : CppStmt) : Std.HashSet String :=
  let a1 := match i? with
    | some (.block ss) => (scanByRefCapturedInStmtList true {} {} ss).1
    | some i => (scanByRefCapturedInStmt true {} {} i).1
    | none => {}
  let a2 := match c? with | some c => scanByRefCapturedInExpr {} a1 c | none => a1
  let a3 := match st? with | some st => (scanByRefCapturedInStmt false {} a2 st).1 | none => a2
  (scanByRefCapturedInStmt false {} a3 b).1

public structure BodyRewriteCfg : Type where
  env : LambdaEnv
  valCaps : Std.HashSet String
  refCaps : Std.HashSet String
  hasThisCap : Bool

mutual
  private partial def rewriteCapExpr (cfg : BodyRewriteCfg) (bound : Std.HashSet String)
      (e : CppExpr) : CppExpr :=
    match e with
    | .thisExpr =>
      if cfg.hasThisCap then .arrow .thisExpr "__cap_this" else .thisExpr
    | .var nm =>
      if bound.contains nm then .var nm
      else if cfg.valCaps.contains nm then .arrow .thisExpr s!"__cap_{nm}"
      else if cfg.refCaps.contains nm then .unary .deref (.arrow .thisExpr s!"__cap_{nm}")
      else if cfg.hasThisCap then
        match cfg.env.origEnclosingClass? with
        | some (clsCanon, _) =>
          let isC := ((cfg.env.sym.classes.get? clsCanon).bind (·.consts.get? nm)).isSome
          if !isC && (lookupPreField? cfg.env clsCanon nm).isSome then
            .arrow (.arrow .thisExpr "__cap_this") nm
          else .var nm
        | none => .var nm
      else .var nm
    | .call [nm] false args =>
      let args' := args.map (rewriteCapExpr cfg bound)
      if bound.contains nm then .call [nm] false args'
      else if cfg.valCaps.contains nm then
        .callExpr (.arrow .thisExpr s!"__cap_{nm}") args'
      else if cfg.refCaps.contains nm then
        .callExpr (.unary .deref (.arrow .thisExpr s!"__cap_{nm}")) args'
      else match cfg.env.origEnclosingClass? with
        | some (clsCanon, _) =>
          match lookupPreMethod? cfg.env clsCanon nm with
          | some md =>
            if md.isStatic then .call [clsCanon, nm] false args'
            else if cfg.hasThisCap then
              .arrowMethodCall (.arrow .thisExpr "__cap_this") nm args'
            else .call [nm] false args'
          | none =>
            if cfg.hasThisCap && (lookupPreField? cfg.env clsCanon nm).isSome then
              .callExpr (.arrow (.arrow .thisExpr "__cap_this") nm) args'
            else .call [nm] false args'
        | none => .call [nm] false args'
    | .lambda defCap caps ps rt? isMut body =>
      let caps' := caps.map fun
        | .initVal nm ie => .initVal nm (rewriteCapExpr cfg bound ie)
        | .initRef nm ie => .initRef nm (rewriteCapExpr cfg bound ie)
        | other => other
      let ps' := ps.map fun p =>
        { p with defaultVal := p.defaultVal.map (rewriteCapExpr cfg bound) }
      .lambda defCap caps' ps' rt? isMut body
    | other => AstMap.mapExprChildrenM (m := Id) (rewriteCapExpr cfg bound) other

  private partial def rewriteCapLVal (cfg : BodyRewriteCfg) (bound : Std.HashSet String)
      (lv : CppLVal) : CppLVal :=
    match lv with
    | .var nm =>
      if bound.contains nm then .var nm
      else if cfg.valCaps.contains nm then .arrow .thisExpr s!"__cap_{nm}"
      else if cfg.refCaps.contains nm then .deref (.arrow .thisExpr s!"__cap_{nm}")
      else if cfg.hasThisCap then
        match cfg.env.origEnclosingClass? with
        | some (clsCanon, _) =>
          if (lookupPreField? cfg.env clsCanon nm).isSome then
            .arrow (.arrow .thisExpr "__cap_this") nm
          else .var nm
        | none => .var nm
      else .var nm
    | .dot b fld => .dot (rewriteCapLVal cfg bound b) fld
    | other => AstMap.mapLValExprsM (m := Id) (rewriteCapExpr cfg bound) other

  private partial def rewriteCapStmtList (cfg : BodyRewriteCfg) (bound0 : Std.HashSet String)
      (ss : List CppStmt) : List CppStmt × Std.HashSet String :=
    ss.foldl (fun (acc, bnd) s =>
      let (s', bnd') := rewriteCapStmt cfg bnd s
      (acc ++ [s'], bnd')) ([], bound0)

  private partial def rewriteCapStmt (cfg : BodyRewriteCfg) (bound : Std.HashSet String)
      (s : CppStmt) : CppStmt × Std.HashSet String :=
    AstMap.mapStmtScoped (rewriteCapExpr cfg) (rewriteCapLVal cfg)
      (rewriteCapStmt cfg) (rewriteCapStmtList cfg) bound s
end

public def rewriteCapStmts (cfg : BodyRewriteCfg) (bound0 : Std.HashSet String)
    (ss : List CppStmt) : List CppStmt × Std.HashSet String :=
  rewriteCapStmtList cfg bound0 ss

/-! ## Return-Type Deduction over Concrete / Rewritten Bodies -/

public def applyUsingPre (env : LambdaEnv) (u : UsingDecl) : LambdaEnv :=
  let cu := env.curUsings
  match u with
  | .namespaceDirective path isG =>
    let tgt := if isG then path else env.curNs ++ path
    let nsL := if cu.usingNamespaces.contains tgt then cu.usingNamespaces
      else cu.usingNamespaces ++ [tgt]
    { env with curUsings := { cu with usingNamespaces := nsL } }
  | .symbolImport path isG =>
    match path.getLast? with
    | some short =>
      let full := resolveSymbolImportPath env.sym env.curNs path isG
      {
        env with
        curUsings := {
          cu with
          symbolImports := cu.symbolImports.insert short full
          localSymbolImports := cu.localSymbolImports.insert short full
        }
      }
    | none => env
  | .typeAlias alias target =>
    match resolveTypeInScope env.sym env.curNs cu target with
    | .ok rty =>
      { env with curUsings := { cu with typeAliases := cu.typeAliases.insert alias rty } }
    | .error _ => env

mutual
  private partial def collectReturnTypesStmtList (env0 : LambdaEnv) (ss : List CppStmt) :
      Except String (List (Option QualType) × LambdaEnv) := do
    let mut cur := env0
    let mut rets : List (Option QualType) := []
    for s in ss do
      let (rs, next) ← collectReturnTypesStmt cur s
      cur := next
      rets := rets ++ rs
    pure (rets, cur)

  private partial def collectReturnTypesStmt (env : LambdaEnv) (s : CppStmt) :
      Except String (List (Option QualType) × LambdaEnv) := do
    match s with
    | .usingStmt u => pure ([], applyUsingPre env u)
    | .block ss =>
      let (rs, _) ← collectReturnTypesStmtList env ss
      pure (rs, env)
    | .decl ty nm init =>
      let rty ← resolveTypeInScope env.sym env.curNs env.curUsings ty
      let isMem := match rty.ty with
        | .ref inner =>
          !isStdSroaQualTy rty &&
          (!inner.isConst || refAbiOf env.sym true false inner.ty == .memPtr ||
            (match init with | .expr e => isMemBackedPreExpr env e | _ => false))
        | _ => isMemOnlyPreQualTy env rty
      pure ([], env.pushLocal { name := nm, ty := rty, isMemBacked := isMem })
    | .autoDecl declTy nm init =>
      let rty ← deduceAutoPre env declTy init
      let isMem := match rty.ty with
        | .ref inner =>
          !isStdSroaQualTy rty &&
          (!inner.isConst || isMemBackedPreExpr env init ||
            refAbiOf env.sym true false inner.ty == .memPtr)
        | _ => isMemOnlyPreQualTy env rty
      pure ([], env.pushLocal { name := nm, ty := rty, isMemBacked := isMem })
    | .structBindDecl isC _ vars init =>
      let ti ← inferPreType env init
      let elemTys : List QualType := match ti.stripRef.ty with
        | .tuple ts => ts
        | _ => []
      let mut next := env
      for (v, ety) in vars.zip elemTys do
        if !v.isDiscard then
          let bty := { ety with isConst := isC || ety.isConst }
          next := next.pushLocal { name := v.name, ty := bty }
      pure ([], next)
    | .ctorDecl ty nm _ =>
      let rty ← resolveTypeInScope env.sym env.curNs env.curUsings ty
      pure ([], env.pushLocal { name := nm, ty := rty, isMemBacked := isMemOnlyPreQualTy env rty })
    | .tryStmt ty nm _ =>
      let rty ←
        if ty.hasAuto then
          pure ty
        else resolveTypeInScope env.sym env.curNs env.curUsings ty
      pure ([], env.pushLocal { name := nm, ty := rty })
    | .callStmt tgts _ _ _ =>
      let mut next := env
      for t in tgts do
        if let .decl dty nm := t then
          let rd ← resolveTypeInScope env.sym env.curNs env.curUsings dty
          next := next.pushLocal { name := nm, ty := rd }
      pure ([], next)
    | .ifStmt _ t e? | .ifConstexprStmt _ t e? =>
      let (r1, _) ← collectReturnTypesStmt env t
      let r2 ← match e? with
        | some el => do pure (← collectReturnTypesStmt env el).1
        | none => pure []
      pure (r1 ++ r2, env)
    | .whileStmt _ b | .doWhileStmt b _ =>
      pure ((← collectReturnTypesStmt env b).1, env)
    | .forStmt i? _ _ b =>
      let (_, fEnv) ← match i? with
        | some (.block ss) => collectReturnTypesStmtList env ss
        | some i => collectReturnTypesStmt env i
        | none => pure ([], env)
      pure ((← collectReturnTypesStmt fEnv b).1, env)
    | .rangeFor ty nm r b =>
      let elemTy ←
        if ty.hasAuto then
          let tr ← inferPreType env r
          match tr.stripRef.ty with
          | .span el | .array el _ | .boringArray el | .inplaceVector el _ =>
            if ty.isRef then pure (QualType.plain (.ref el))
            else pure { el with isConst := ty.isConst }
          | _ => pure ty
        else resolveTypeInScope env.sym env.curNs env.curUsings ty
      let rLoc : PreLocal := { name := nm, ty := elemTy, isMemBacked := elemTy.isRef }
      pure ((← collectReturnTypesStmt (env.pushLocal rLoc) b).1, env)
    | .switchStmt _ arms =>
      let mut all : List (Option QualType) := []
      for arm in arms do
        let (rs, _) ← collectReturnTypesStmtList env arm.body
        all := all ++ rs
      pure (all, env)
    | .labelStmt _ inner => collectReturnTypesStmt env inner
    | .retStmt [] => pure ([none], env)
    | .retStmt [e] =>
      let te ← inferPreType env e
      let valTy := { te.stripRef with isConst := false }
      if valTy.ty == .nullptrTy then
        throw "cannot deduce return type from 'nullptr' (specify explicit '-> T *' return type)"
      if valTy.ty == .void then
        pure ([none], env)
      else
        pure ([some valTy], env)
    | .retStmt es =>
      let ts ← es.mapM fun e => do
        let te ← inferPreType env e
        pure { te.stripRef with isConst := false }
      pure ([some (QualType.plain (.tuple ts))], env)
    | _ => pure ([], env)
end

public def deduceBodyReturnType (ctxLabel : String) (env : LambdaEnv) (body : List CppStmt) :
    Except String QualType := do
  let (rets, _) ← collectReturnTypesStmtList env body
  match rets with
  | [] => pure (QualType.plain .void)
  | r0 :: rest =>
    match r0 with
    | none =>
      if rest.any (·.isSome) then
        throw s!"conflicting deduced return types in {ctxLabel} ('void' vs non-void value)"
      pure (QualType.plain .void)
    | some t0 =>
      for r in rest do
        match r with
        | none =>
          throw s!"conflicting deduced return types in {ctxLabel} (non-void value vs 'void')"
        | some ti =>
          if !canonTypeEq env.sym t0.ty ti.ty then
            throw (s!"conflicting deduced return types in {ctxLabel}: " ++
              s!"'{ppQualType t0}' vs '{ppQualType ti}'")
      pure t0

/-! ## Bottom-Up Closure Class Synthesis -/

public def registerClosureClass (clsNm : String) (curNs : List String) (cd : ClassDecl)
    (hasMoveOnlyField : Bool) (hasLocRefCap : Bool := false) : LambdaM Unit := do
  modify fun st => Id.run do
    let mut fieldInfos : List FieldInfo := []
    let mut c0Fields : List FieldDecl := []
    for f in cd.fields do
      if let some fnm := f.name then
        fieldInfos := fieldInfos ++ [{ name := fnm, ty := f.ty, access := f.access }]
      if let .ok c0t := qualTypeToLayoutC0Type st.sym f.ty then
        c0Fields := c0Fields ++ [{ name := f.name, ty := c0t }]
    let lenv := buildCppLayoutEnv st.sym
    let (sz, al, locs) :=
      if c0Fields.isEmpty then (1, 1, [])
      else match layoutAggregate lenv false c0Fields with
        | .ok lay => (lay.size, lay.align, lay.fields)
        | .error _ => (8, 8, [])
    let kind := classifyClassKindDeep st.sym false sz fieldInfos cd.fields
    let ci : ClassInfo := {
      canonName := clsNm, nsPath := curNs, rawName := clsNm
      isClass := false, isUnion := false, kind
      sizeBytes := sz, alignBytes := al, fieldLocs := locs, fields := fieldInfos
      isLambdaClosure := true, friendOfClass := cd.friendOfClass
    }
    let nsKey := manglePath curNs
    let subNs := (st.sym.nsClasses.getD nsKey {}).insert clsNm clsNm
    let sym' := {
      st.sym with
      classes := st.sym.classes.insert clsNm ci
      nsClasses := st.sym.nsClasses.insert nsKey subNs
    }
    let mo' := if hasMoveOnlyField then st.moveOnlyClasses.insert clsNm else st.moveOnlyClasses
    let lr' :=
      if hasLocRefCap then st.localRefClosureClasses.insert clsNm else st.localRefClosureClasses
    return {
      st with
      sym := sym'
      clsDecls := st.clsDecls.insert clsNm cd
      moveOnlyClasses := mo'
      localRefClosureClasses := lr'
      emittedClasses := st.emittedClasses ++ [cd]
    }

/-! ## By-Reference Stack-Slot Promotion & Closure Synthesis Helpers -/

public def toSingleStmt : List CppStmt → CppStmt
  | [s] => s
  | ss => .block ss

public def emitScalarSlotPromotion (nm : String) (valTy : QualType) (initExpr? : Option CppExpr)
    (isParam : Bool := false) : LambdaM (List CppStmt × PreLocal) := do
  let st ← get
  let slotId := st.nextId
  modify fun s => { s with nextId := s.nextId + 1 }
  let slotNm := s!"__capslot_{slotId}_{nm}"
  let slotElemTy := { valTy with isConst := false }
  let slotArrTy := QualType.plain (.array slotElemTy (some 1))
  let slotIdx0 : CppExpr := .index (.var slotNm) (.intLit 0 .ull true)
  let slotDecl : CppStmt := .decl slotArrTy slotNm .zeroInit
  let assignStmts : List CppStmt := match initExpr? with
    | some e => [.assign (.index (.var slotNm) (.intLit 0 .ull true)) none e]
    | none => []
  let refTy := QualType.plain (.ref valTy)
  let refDecl : CppStmt := .decl refTy nm (.expr slotIdx0)
  let loc : PreLocal := {
    name := nm, ty := refTy, isMemBacked := true
    isLocalStackSlot := true, isPromotedRef := true, isParam
  }
  pure (slotDecl :: assignStmts ++ [refDecl], loc)

public def promoteByRefParams (env : LambdaEnv) (retTy : QualType) (params : List ParamDecl)
    (body : List CppStmt) :
    LambdaM (List ParamDecl × List CppStmt × List PreLocal × Std.HashMap String String) := do
  let bodyCaps0 := scanByRefCapturedLocals body
  let bodyCaps := match env.sym.contextParam with
    | some (ctxNm, _) => bodyCaps0.erase ctxNm
    | none => bodyCaps0
  let mut params' : List ParamDecl := []
  let mut prependStmts : List CppStmt := []
  let mut locs : List PreLocal := []
  let mut renamed : Std.HashMap String String := {}
  for idx in [:params.length] do
    let p := params[idx]!
    let rty := (resolveTypeInScope env.sym env.curNs env.curUsings p.ty).toOption.getD p.ty
    match p.name with
    | some pnm =>
      if bodyCaps.contains pnm && isScalarSlotPromotableTy env rty then
        let newPnm := s!"__cap_param_{pnm}"
        params' := params' ++ [{ p with name := some newPnm }]
        renamed := renamed.insert pnm newPnm
        let (slotStmts, loc) ←
          emitScalarSlotPromotion pnm rty (some (.var newPnm)) (isParam := true)
        prependStmts := prependStmts ++ slotStmts
        locs := loc :: locs
      else
        params' := params' ++ [p]
        let isMem := match rty.ty with
          | .ref inner =>
            !isStdSroaQualTy rty &&
            fnParamRefAbiForSig env.sym false retTy params idx inner == .memPtr
          | _ => false
        locs := { name := pnm, ty := rty, isMemBacked := isMem, isParam := true } :: locs
    | none =>
      params' := params' ++ [p]
  pure (params', prependStmts, locs, renamed)

public partial def renameVarsInExpr (rm : Std.HashMap String String)
    (bound : Std.HashSet String) (e : CppExpr) : CppExpr :=
  if rm.isEmpty then e
  else match e with
  | .var nm =>
    if bound.contains nm then .var nm
    else match rm.get? nm with
      | some nm' => .var nm'
      | none => .var nm
  | .lambda defCap caps ps rt? isMut body =>
    let caps' := caps.map fun
      | .byVal n =>
        if !bound.contains n then
          match rm.get? n with | some n' => .initVal n (.var n') | none => .byVal n
        else .byVal n
      | .initVal n ie => .initVal n (renameVarsInExpr rm bound ie)
      | .initRef n ie => .initRef n (renameVarsInExpr rm bound ie)
      | other => other
    let ps' := ps.map fun p => { p with defaultVal := p.defaultVal.map (renameVarsInExpr rm bound) }
    .lambda defCap caps' ps' rt? isMut body
  | other => AstMap.mapExprChildrenM (m := Id) (renameVarsInExpr rm bound) other

public structure ClosureCapPlan : Type where
  fields : List CppFieldDecl := []
  ctorParams : List ParamDecl := []
  ctorInits : List MemberInit := []
  ctorCallArgs : List CppExpr := []
  valCaps : Std.HashSet String := {}
  refCaps : Std.HashSet String := {}
  outerCapLocals : List PreLocal := []
  hasThisCap : Bool := false
  hasMoveOnlyField : Bool := false
  hasLocRefCap : Bool := false

public def buildClosureCaptures (env : LambdaEnv) (localRefCls : Std.HashSet String)
    (allCaps : List LambdaCapture) (isMutable : Bool) : Except String ClosureCapPlan := do
  let mut fields : List CppFieldDecl := []
  let mut ctorParams : List ParamDecl := []
  let mut ctorInits : List MemberInit := []
  let mut ctorCallArgs : List CppExpr := []
  let mut valCaps : Std.HashSet String := {}
  let mut refCaps : Std.HashSet String := {}
  let mut outerCapLocals : List PreLocal := []
  let mut hasThisCap := false
  let mut hasMoveOnlyField := false
  let mut hasLocRefCap := false
  for idx in [:allCaps.length] do
    let c := allCaps[idx]!
    let pArgNm := s!"__cp_{idx}"
    match c with
    | .thisCap =>
      if env.inStaticMethod then
        throw "'this' cannot be captured inside a static member function"
      let some (encCls, encConst) := env.origEnclosingClass?
        | throw "'this' cannot be captured outside a non-static class member function"
      let some thisE := env.thisExpr?
        | throw "'this' cannot be captured because enclosing lambda did not capture 'this'"
      hasThisCap := true
      let thisPtrTy :=
        QualType.plain (.ptr { ty := .structTag [encCls] false, isConst := encConst })
      fields := fields ++ [{ name := some "__cap_this", ty := thisPtrTy }]
      ctorParams := ctorParams ++ [{ ty := thisPtrTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := "__cap_this", args := [.var pArgNm] }]
      ctorCallArgs := ctorCallArgs ++ [thisE]
    | .byVal nm =>
      let some loc := env.lookupLocal nm
        | throw s!"cannot capture unbound local variable '{nm}' by value"
      let valTy := { loc.ty.stripRef with isConst := false }
      if valTy.ty == .void || valTy.ty == .nullptrTy then
        throw s!"cannot capture variable '{nm}' of type '{ppQualType valTy}' by value"
      let fldNm := s!"__cap_{nm}"
      valCaps := valCaps.insert nm
      if isMoveOnlyQualTy env valTy then hasMoveOnlyField := true
      let holdsStack :=
        loc.holdsLocalStackAddr || (!loc.isParam && (loc.ty.stripRef.ty matches .array _ _))
      if qualTypeHasLocalRefClosure localRefCls env.sym valTy || holdsStack then
        hasLocRefCap := true
      fields := fields ++ [{ name := some fldNm, ty := valTy }]
      ctorParams := ctorParams ++ [{ ty := valTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
      ctorCallArgs := ctorCallArgs ++ [loc.captureExpr?.getD (.var nm)]
      outerCapLocals := outerCapLocals ++ [{
        name := nm, ty := { valTy with isConst := !isMutable }
        isMemBacked := false, holdsLocalStackAddr := holdsStack
        captureExpr? := some (.arrow .thisExpr fldNm)
      }]
    | .initVal nm initE =>
      let infTy ← inferPreType env initE
      let valTy := { infTy.stripRef with isConst := false }
      if valTy.ty == .void then
        throw s!"init-capture '{nm}' cannot have 'void' initializer"
      if valTy.ty == .nullptrTy then
        throw s!"cannot deduce init-capture '{nm}' type from 'nullptr' (cast explicitly)"
      let fldNm := s!"__cap_{nm}"
      valCaps := valCaps.insert nm
      let isMo := isMoveOnlyQualTy env valTy
      if isMo then hasMoveOnlyField := true
      let holdsStack :=
        exprContainsLocalStackAddr env initE || exprIsLocalRefClosure env localRefCls initE
      if qualTypeHasLocalRefClosure localRefCls env.sym valTy || holdsStack then
        hasLocRefCap := true
      let useMoveParam := isMo && !isLValPreExpr env initE
      let pTy := if useMoveParam then QualType.plain (.rvalRef valTy) else valTy
      let initRefArg := if useMoveParam then CppExpr.stdMove (.var pArgNm) else .var pArgNm
      fields := fields ++ [{ name := some fldNm, ty := valTy }]
      ctorParams := ctorParams ++ [{ ty := pTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [initRefArg] }]
      ctorCallArgs := ctorCallArgs ++ [initE]
      outerCapLocals := outerCapLocals ++ [{
        name := nm, ty := { valTy with isConst := !isMutable }
        isMemBacked := false, holdsLocalStackAddr := holdsStack
        captureExpr? := some (.arrow .thisExpr fldNm)
      }]
    | .byRef nm =>
      let some loc := env.lookupLocal nm
        | throw s!"cannot capture unbound local variable '{nm}' by reference"
      if !loc.isMemBacked then
        throw (s!"capture-by-reference '[&{nm}]' of non-memory-backed variable '{nm}' is " ++
          "not supported without stackalloc (pass 'T *' or 'T &', or capture by value)")
      if loc.isLocalStackSlot then hasLocRefCap := true
      let pointee := loc.ty.stripRef
      let ptrTy := QualType.plain (.ptr pointee)
      let fldNm := s!"__cap_{nm}"
      refCaps := refCaps.insert nm
      fields := fields ++ [{ name := some fldNm, ty := ptrTy }]
      ctorParams := ctorParams ++ [{ ty := ptrTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
      let addrE := match loc.captureExpr? with
        | some (.unary .deref pE) => pE
        | some ce => .unary .addrOf ce
        | none => .unary .addrOf (.var nm)
      ctorCallArgs := ctorCallArgs ++ [addrE]
      outerCapLocals := outerCapLocals ++ [{
        name := nm, ty := QualType.plain (.ref pointee)
        isMemBacked := true, isLocalStackSlot := loc.isLocalStackSlot
        holdsLocalStackAddr := loc.holdsLocalStackAddr
        captureExpr? := some (.unary .deref (.arrow .thisExpr fldNm))
      }]
    | .initRef nm initE =>
      let infTy ← inferPreType env initE
      if !isLValPreExpr env initE then
        throw s!"reference init-capture '[&{nm} = ...]' requires an lvalue initializer"
      if !isMemBackedPreExpr env initE then
        throw (s!"reference init-capture '[&{nm} = ...]' requires memory-backed storage " ++
          "(e.g. '*ptr', 'ptr->field', 'arr[i]', or 'T &' parameter)")
      let isLocSlot := exprRootsAtLocalStackSlot env initE
      if isLocSlot then hasLocRefCap := true
      let pointee := infTy.stripRef
      let ptrTy := QualType.plain (.ptr pointee)
      let fldNm := s!"__cap_{nm}"
      refCaps := refCaps.insert nm
      fields := fields ++ [{ name := some fldNm, ty := ptrTy }]
      ctorParams := ctorParams ++ [{ ty := ptrTy, name := some pArgNm }]
      ctorInits := ctorInits ++ [{ fieldName := fldNm, args := [.var pArgNm] }]
      let addrE := match initE with
        | .unary .deref pE => pE
        | _ => .unary .addrOf initE
      ctorCallArgs := ctorCallArgs ++ [addrE]
      outerCapLocals := outerCapLocals ++ [{
        name := nm, ty := QualType.plain (.ref pointee)
        isMemBacked := true, isLocalStackSlot := isLocSlot
        holdsLocalStackAddr := exprContainsLocalStackAddr env initE
        captureExpr? := some (.unary .deref (.arrow .thisExpr fldNm))
      }]
  pure {
    fields, ctorParams, ctorInits, ctorCallArgs, valCaps, refCaps
    outerCapLocals, hasThisCap, hasMoveOnlyField, hasLocRefCap
  }

private def resolveClsParamTys (env : LambdaEnv) (clsCanon : String) (ps : List ParamDecl) :
    List QualType :=
  let cCi := env.sym.classes.get? clsCanon
  let cNs := cCi.map (·.nsPath) |>.getD []
  let cUs := (env.sym.activeUsings cNs).merge
    { typeAliases := cCi.map (·.typeAliases) |>.getD {} }
  ps.map fun p => (resolveTypeInScope env.sym cNs cUs p.ty).toOption.getD p.ty

public def resolveCtorParamLists (env : LambdaEnv) (clsCanon : String) :
    List (List QualType) :=
  match env.clsDecls.get? clsCanon with
  | some cd => cd.ctors.map fun c => resolveClsParamTys env clsCanon c.params
  | none => []

public def resolveMethodCallParamLists (env : LambdaEnv) (clsCanon meth : String) :
    List (List QualType) :=
  (lookupPreMethods env clsCanon meth).map fun m => resolveClsParamTys env clsCanon m.params

public def resolveFnCallParamLists (env : LambdaEnv) (fnPath : List String) (isG : Bool) :
    List (List QualType) := Id.run do
  if !isG && fnPath.length == 1 then
    if let some loc := env.lookupLocal fnPath.head! then
      if let some ps := expectedCallableParamTys? loc.ty then
        return [ps]
      return []
  if let .ok (some clsCanon) := resolveClassInScope env.sym env.curNs env.curUsings fnPath isG then
    return resolveCtorParamLists env clsCanon
  if fnPath.length >= 2 then
    if let .ok (some clsCanon) :=
        resolveClassInScope env.sym env.curNs env.curUsings fnPath.dropLast isG then
      return resolveMethodCallParamLists env clsCanon fnPath.getLast!
  if !isG && fnPath.length == 1 then
    let mNm := fnPath.head!
    for enc? in [env.enclosingClass?, env.origEnclosingClass?] do
      if let some (clsCanon, _) := enc? then
        let ms := resolveMethodCallParamLists env clsCanon mNm
        if !ms.isEmpty then return ms
        if let some fty := lookupPreField? env clsCanon mNm then
          if let .ok rf := resolveClsRetTy env clsCanon fty then
            if let some ps := expectedCallableParamTys? rf then
              return [ps]
  if let .ok (some stem) := resolveFnStemInScope env.sym env.curNs env.curUsings fnPath isG then
    let ovs := env.sym.fnOverloads.getD stem []
    if !ovs.isEmpty then
      return ovs.map fun fi => fi.params.map (·.ty)
    if let some fi := env.sym.fnByMangled.get? stem then
      return [fi.params.map (·.ty)]
  return []

end LeanQbe.T.Frontend.C0.Cpp
