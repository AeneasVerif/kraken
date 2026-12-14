/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.Abi16B
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import LeanQbe.T.Frontend.C0.Cpp.ConstRefAlias
public import LeanQbe.T.Frontend.C0.Cpp.StdTypesRaii
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Pass-3 Context, `ResolveHooks`, Type Compatibility & Upcast Coercions (`Cpp.ConstRefCompat`)

Extracted from `ConstRef.lean` to keep module sizes well below limits:
* `LocalVarInfo`, `CheckCtx`, `TypedExpr`, `ResolveHooks`, and `ResolveHooks.compose`
* `fieldQualType` (`mutable`-aware field qualification propagation)
* `projectExprToBase` (`__base` chain projection for transparent `.regHandle` & `.memPtr` upcasts)
* `validateFnTargetForSig`, `tryCoerceToFnPtr`, `tryCoerceToFnRef`
* `checkValueInitMoveCopy`, `checkValueAssignMoveCopy`
* `checkAssignCompat`, `coerceAssignCompat`, `checkCastCompat`
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Pass 3 Context, Typed Expressions & `ResolveHooks` Extension Point -/

/-- Local variable or parameter binding tracked during Pass 3 checking. -/
public structure LocalVarInfo : Type where
  name : String
  ty : QualType
  isLVal : Bool := true
  isMemBacked : Bool := false
  isParam : Bool := false
  pointsToLocal : Bool := false
  pointsToConstTable : Bool := false
  fromConstPtrInt : Bool := false
  constexprVal : Option Int := none
  deriving Repr, BEq, Inhabited

/-- Context threaded through Pass 3 checking and `ResolveHooks` callbacks. -/
public structure CheckCtx : Type where
  sym : SymbolTable
  curNs : List String := []
  curUsings : ScopeUsings := {}
  enclosingClass : Option String := none
  thisIsConst : Bool := false
  inCtorOrDtor : Bool := false
  inUnevaluated : Bool := false
  retTy : QualType := QualType.plain .void
  locals : List LocalVarInfo := []
  frozenLocals : Std.HashMap String String := {}
  addrTakenLocals : Std.HashSet String := {}
  promoteScalarAddr : Bool := true
  allowContextParam : Bool := true
  deriving Inhabited

public def CheckCtx.lookupLocal (ctx : CheckCtx) (nm : String) : Option LocalVarInfo :=
  match ctx.locals.find? (·.name == nm) with
  | some lv => some lv
  | none =>
    if ctx.allowContextParam then
      match ctx.sym.contextParam with
      | some (ctxNm, ctxTy) =>
        if nm == ctxNm then
          some {
            name := ctxNm, ty := { ctxTy with isConst := true }
            isLVal := true, isMemBacked := false, isParam := true
          }
        else none
      | none => none
    else none

public def CheckCtx.pushLocal (ctx : CheckCtx) (lv : LocalVarInfo) : CheckCtx :=
  { ctx with locals := lv :: ctx.locals }

/-- Extract root variable name of an lvalue expression (`.var` / `.field` / `this->fld`). -/
def rootLValVarName? : CppExpr → Option String
  | .var nm => some nm
  | .thisExpr => some "this"
  | .arrow .thisExpr fld => some s!"this->{fld}"
  | .field base _ => rootLValVarName? base
  | _ => none

/-- Extract all root variable names of an lvalue expression (including both branches of `?:`). -/
public partial def rootLValVarNames : CppExpr → List String
  | .var nm => [nm]
  | .thisExpr => ["this"]
  | .arrow .thisExpr fld => [s!"this->{fld}"]
  | .field base _ => rootLValVarNames base
  | .ternary _ t f => rootLValVarNames t ++ rootLValVarNames f
  | _ => []

/-- Extract root variable name of a `CppLVal`. -/
public def rootLValVarOfLVal : CppLVal → Option String
  | .var nm => some nm
  | .arrow .thisExpr fld => some s!"this->{fld}"
  | .dot base _ => rootLValVarOfLVal base
  | _ => none

/-- Fail closed if local `nm` (or `this->field` in a register/SROA method) is currently frozen by
a register-ABI `const T &` alias. -/
public def CheckCtx.checkNotFrozenVar (ctx : CheckCtx) (nm : String) : Except String Unit := do
  if let some aliasNm := ctx.frozenLocals.get? nm then
    throw s!"cannot modify local variable '{nm}' while const reference '{aliasNm}' aliases it"
  if nm == "this" then
    if let some (fk, aliasNm) := ctx.frozenLocals.toList.find? (fun (k, _) =>
        k.startsWith "this->") then
      throw s!"cannot modify '{fk}' while const reference '{aliasNm}' aliases it"

/-- Fail closed if expression `e` refers to a frozen local variable or `this->field`. -/
public def CheckCtx.checkNotFrozenExpr (ctx : CheckCtx) (e : CppExpr) : Except String Unit := do
  if let some rootNm := rootLValVarName? e then
    ctx.checkNotFrozenVar rootNm

/-- True iff the enclosing class `this` may be lowered to `.regThis` or `.sroaThis`. -/
public def CheckCtx.enclosingThisMayBeNonMem (ctx : CheckCtx) : Bool :=
  match ctx.enclosingClass.bind ctx.sym.classes.get? with
  | some ci => ci.kind != .memOnly
  | none => false

/-- Record `srcNm` as frozen while register-ABI `const T &` `refNm` is in scope. -/
public def CheckCtx.freezeLocalAlias (ctx : CheckCtx) (refNm srcNm : String) : CheckCtx :=
  { ctx with frozenLocals := ctx.frozenLocals.insert srcNm refNm }

public def CheckCtx.localConstMap (ctx : CheckCtx) : Std.HashMap String Int :=
  ctx.locals.foldr (fun lv acc =>
    match lv.constexprVal with
    | some v => acc.insert lv.name v
    | none => acc) {}

/-- Result of bottom-up typing and rewriting a single `CppExpr`. -/
public structure TypedExpr : Type where
  expr : CppExpr
  ty : QualType
  isLVal : Bool := false
  isMemBacked : Bool := false
  fromConstPtrInt : Bool := false
  deriving Repr, BEq, Inhabited

/-- Recursive sub-expression checker passed into `ResolveHooks` callbacks. -/
public abbrev CheckExprFn := CheckCtx → CppExpr → Except String TypedExpr

/-- Extension hooks plugging PR-CPP-2 (`ClassRaii`) and PR-CPP-3 (`OverloadStd`) cleanly into
`checkAndResolveBodies` without modifying `ConstRef.lean`. -/
public structure ResolveHooks : Type where
  resolveUnqualIdent : CheckCtx → String → Except String (Option TypedExpr) :=
    fun _ _ => pure none
  checkFieldAccess : CheckCtx → TypedExpr → String → Bool → Except String (Option TypedExpr) :=
    fun _ _ _ _ => pure none
  resolveCall : CheckCtx → List String → Bool → List TypedExpr →
      Except String (Option TypedExpr) :=
    fun _ _ _ _ => pure none
  resolveMethodCall : CheckCtx → TypedExpr → String → Bool → List TypedExpr →
      Except String (Option TypedExpr) :=
    fun _ _ _ _ _ => pure none
  resolveBinaryOp : CheckCtx → BinOp → TypedExpr → TypedExpr →
      Except String (Option TypedExpr) :=
    fun _ _ _ _ => pure none
  resolveUnaryOp : CheckCtx → UnaryOp → TypedExpr → Except String (Option TypedExpr) :=
    fun _ _ _ => pure none
  resolveIndex : CheckCtx → TypedExpr → TypedExpr → Except String (Option TypedExpr) :=
    fun _ _ _ => pure none
  resolveCondConv : CheckCtx → TypedExpr → Except String (Option TypedExpr) :=
    fun _ _ => pure none
  resolveSpecialExpr : CheckCtx → CheckExprFn → CppExpr → Except String (Option TypedExpr) :=
    fun _ _ _ => pure none
  checkCopyable : CheckCtx → QualType → Except String Unit :=
    fun _ _ => pure ()
  resolveStructBindTypes : CheckCtx → TypedExpr → Except String (Option (List QualType)) :=
    fun _ _ => pure none
  resolveSpecialStmt : CheckCtx → CheckExprFn → CppStmt →
      Except String (Option (CppStmt × List LocalVarInfo)) :=
    fun _ _ _ => pure none

private def orElseOptM {α : Type} (m1 m2 : Except String (Option α)) :
    Except String (Option α) := do
  match ← m1 with
  | some v => pure (some v)
  | none => m2

/-- Compose two `ResolveHooks` (`h1` takes precedence over `h2`; both `checkCopyable` run). -/
public def ResolveHooks.compose (h1 h2 : ResolveHooks) : ResolveHooks := {
  resolveUnqualIdent := fun ctx nm =>
    orElseOptM (h1.resolveUnqualIdent ctx nm) (h2.resolveUnqualIdent ctx nm)
  checkFieldAccess := fun ctx b f isArr =>
    orElseOptM (h1.checkFieldAccess ctx b f isArr) (h2.checkFieldAccess ctx b f isArr)
  resolveCall := fun ctx fn isG args =>
    orElseOptM (h1.resolveCall ctx fn isG args) (h2.resolveCall ctx fn isG args)
  resolveMethodCall := fun ctx recv m isArr args =>
    orElseOptM (h1.resolveMethodCall ctx recv m isArr args)
      (h2.resolveMethodCall ctx recv m isArr args)
  resolveBinaryOp := fun ctx op l r =>
    orElseOptM (h1.resolveBinaryOp ctx op l r) (h2.resolveBinaryOp ctx op l r)
  resolveUnaryOp := fun ctx op e =>
    orElseOptM (h1.resolveUnaryOp ctx op e) (h2.resolveUnaryOp ctx op e)
  resolveIndex := fun ctx a i =>
    orElseOptM (h1.resolveIndex ctx a i) (h2.resolveIndex ctx a i)
  resolveCondConv := fun ctx e =>
    orElseOptM (h1.resolveCondConv ctx e) (h2.resolveCondConv ctx e)
  resolveSpecialExpr := fun ctx chk e =>
    orElseOptM (h1.resolveSpecialExpr ctx chk e) (h2.resolveSpecialExpr ctx chk e)
  checkCopyable := fun ctx qt => do
    h1.checkCopyable ctx qt
    h2.checkCopyable ctx qt
  resolveStructBindTypes := fun ctx te =>
    orElseOptM (h1.resolveStructBindTypes ctx te) (h2.resolveStructBindTypes ctx te)
  resolveSpecialStmt := fun ctx chk s =>
    orElseOptM (h1.resolveSpecialStmt ctx chk s) (h2.resolveSpecialStmt ctx chk s)
}

/-! ## `mutable`-Aware Field Qualification & Base-Subobject Projection -/

/-- Effective `QualType` of field `fi` accessed on an object with constness `objIsConst`:
`mutable` fields remain non-const even when accessed through a `const` object or `const` method. -/
public def fieldQualType (objIsConst : Bool) (fi : FieldInfo) : QualType :=
  if fi.isMutable then fi.ty
  else qualTypePropagateConst objIsConst fi.ty

/-- Project value/lvalue expression `e` of derived class `sc` to base class `tc` by chaining
`d = baseChainDepth sym sc tc` `.__base` projections (distributing inside ternary branches). -/
partial def projectExprToBase (sym : SymbolTable) (e : CppExpr) (sc tc : String) : CppExpr :=
  match baseChainDepth sym sc tc with
  | some (d + 1) =>
    match e with
    | .ternary c t f =>
      .ternary c (projectExprToBase sym t sc tc) (projectExprToBase sym f sc tc)
    | _ => (List.range (d + 1)).foldl (fun acc _ => CppExpr.field acc "__base") e
  | _ => e

/-! ## Type Compatibility, `const` Soundness & Cast Rules -/

public def validateFnTargetForSig (sym : SymbolTable) (mangledName : String)
    (retTy : QualType) (paramTys : List QualType) (ctxDesc : String) : Except String Unit := do
  if mangledName == "c0_abort" then
    throw s!"{ctxDesc}: cannot form function pointer to exit symbol 'c0_abort'"
  if let some fi := sym.fnByMangled.get? mangledName then
    if fi.isDeleted then
      throw s!"{ctxDesc}: cannot form function pointer to deleted function '{mangledName}'"
    let sigPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
      { ty := normFnPtrParamTy pt, name := some s!"__fp_{k}" }
    for idx in [:sigPs.length] do
      if let .ref inner := sigPs[idx]!.ty.ty then
        let wantAbi := fnParamRefAbiForSig sym false retTy sigPs idx inner
        let gotAbi := fnParamRefAbiAt sym mangledName idx inner
        if wantAbi != gotAbi then
          throw (s!"{ctxDesc}: function '{mangledName}' reference parameter ABI does not " ++
            "match function-pointer signature (due to mutable reinterpret_cast)")

/-- Coerce `src` to target function pointer `(paramTys -> retTy)`, decaying stateless lambdas,
`nullptr`, and overloaded function/static-method references while rejecting capturing lambdas. -/
public def tryCoerceToFnPtr (sym : SymbolTable) (retTy : QualType) (paramTys : List QualType)
    (src : TypedExpr) (ctxDesc : String) (enclosingCls? : Option String := none) :
    Except String CppExpr := do
  let srcVal := src.ty.stripRef
  let sigKey := fnPtrSigKey retTy paramTys
  match srcVal.ty with
  | .nullptrTy => pure mkFnNullExpr
  | .fnPtr sRet sPs =>
    if fnPtrSigsMatch sym retTy paramTys sRet sPs then
      pure src.expr
    else
      throw (s!"{ctxDesc}: incompatible function pointer types: " ++
        s!"expected {repr (CppType.fnPtr retTy paramTys)}, got {repr srcVal.ty}")
  | .named ["__cpp0_ov_fnset", stem] false =>
    let matches_ := (sym.fnOverloads.getD stem []).filter fun fi =>
      fnPtrSigsMatch sym retTy paramTys fi.retTy (fi.params.map (·.ty))
    match matches_ with
    | [winner] =>
      validateFnTargetForSig sym winner.mangledName retTy paramTys ctxDesc
      pure (mkFnRefExpr sigKey winner.mangledName)
    | [] =>
      throw s!"{ctxDesc}: no overload of '{stem}' matches target function-pointer signature"
    | _ =>
      throw s!"{ctxDesc}: ambiguous overload of '{stem}' for target function-pointer signature"
  | .named ["__cpp0_ov_methset", clsCanon, methNm] false =>
    let cands := ((sym.classes.get? clsCanon).bind (·.methods.get? methNm)).getD []
    let matches_ := cands.filter fun mi =>
      mi.isStatic && fnPtrSigsMatch sym retTy paramTys mi.retTy (mi.params.map (·.ty))
    match matches_ with
    | [winner] =>
      checkMemberAccess sym enclosingCls? clsCanon winner.access
        s!"static method '{clsCanon}::{methNm}'"
      validateFnTargetForSig sym winner.mangledName retTy paramTys ctxDesc
      pure (mkFnRefExpr sigKey winner.mangledName)
    | [] =>
      if cands.any (fun m => !m.isStatic) then
        throw (s!"{ctxDesc}: cannot form function pointer to non-static member function " ++
          s!"'{clsCanon}::{methNm}'")
      else
        throw (s!"{ctxDesc}: no static method '{clsCanon}::{methNm}' matches target " ++
          "function-pointer signature")
    | _ =>
      throw s!"{ctxDesc}: ambiguous static method '{clsCanon}::{methNm}' for function pointer"
  | _ =>
    if let some clsCanon := cppClassOfType? sym srcVal.ty then
      if let some ci := sym.classes.get? clsCanon then
        if let some invMis := ci.methods.get? "__invoke" then
          if !invMis.isEmpty then
            let hits := invMis.filter fun invMi =>
              fnPtrSigsMatch sym retTy paramTys invMi.retTy (invMi.params.map (·.ty))
            match hits with
            | [invMi] =>
              validateFnTargetForSig sym invMi.mangledName retTy paramTys ctxDesc
              return mkFnRefExpr sigKey invMi.mangledName
            | [] =>
              throw s!"{ctxDesc}: stateless lambda signature does not match target function pointer"
            | _ =>
              throw s!"{ctxDesc}: ambiguous stateless lambda conversion to function pointer"
        if ci.isLambdaClosure then
          throw s!"{ctxDesc}: capturing lambda cannot convert to a function pointer"
      throw s!"{ctxDesc}: cannot convert class '{clsCanon}' to function pointer"
    throw s!"{ctxDesc}: cannot convert {repr srcVal.ty} to function pointer"

private def parseDirectFnRefTarget? : CppExpr → Option String
  | .call [fn] _ [] =>
    if fn.startsWith fnRefSentinelPfx then
      let rest := (fn.drop fnRefSentinelPfx.length).toString
      match rest.splitOn ":" with
      | [_, tgt] => some tgt
      | _ => none
    else none
  | _ => none

/-- Coerce `src` into a `cpp0::function_ref<retTy(paramTys...)>` (`clsNm`), supporting `nullptr`,
free functions, static methods, stateless lambdas, capturing lambdas, and user functors. -/
public def tryCoerceToFnRef (sym : SymbolTable) (clsNm : String) (retTy : QualType)
    (paramTys : List QualType) (src : TypedExpr) (ctxDesc : String)
    (enclosingCls? : Option String := none) : Except String CppExpr := do
  let srcVal := src.ty.stripRef
  if cppClassOfType? sym srcVal.ty == some clsNm then
    return src.expr
  match srcVal.ty with
  | .nullptrTy =>
    return .call [mkFnRefBindNullSentinel clsNm] true []
  | .fnPtr sRet sPs =>
    if !fnPtrSigsMatch sym retTy paramTys sRet sPs then
      throw s!"{ctxDesc}: function signature does not match cpp0::function_ref target"
    if let some tgt := parseDirectFnRefTarget? src.expr then
      validateFnTargetForSig sym tgt retTy paramTys ctxDesc
      return .call [mkFnRefBindStaticSentinel clsNm tgt] true []
    throw (s!"{ctxDesc}: cannot bind cpp0::function_ref to runtime function-pointer variable " ++
      "(pass a function name, lambda, or functor)")
  | .named ["__cpp0_ov_fnset", stem] false =>
    let hits := (sym.fnOverloads.getD stem []).filter fun fi =>
      fnPtrSigsMatch sym retTy paramTys fi.retTy (fi.params.map (·.ty))
    match hits with
    | [w] =>
      validateFnTargetForSig sym w.mangledName retTy paramTys ctxDesc
      return .call [mkFnRefBindStaticSentinel clsNm w.mangledName] true []
    | [] => throw s!"{ctxDesc}: no overload of '{stem}' matches cpp0::function_ref signature"
    | _ => throw s!"{ctxDesc}: ambiguous overload of '{stem}' for cpp0::function_ref"
  | .named ["__cpp0_ov_methset", mCls, methNm] false =>
    let cands := ((sym.classes.get? mCls).bind (·.methods.get? methNm)).getD []
    let hits := cands.filter fun mi =>
      mi.isStatic && fnPtrSigsMatch sym retTy paramTys mi.retTy (mi.params.map (·.ty))
    match hits with
    | [w] =>
      checkMemberAccess sym enclosingCls? mCls w.access s!"static method '{mCls}::{methNm}'"
      validateFnTargetForSig sym w.mangledName retTy paramTys ctxDesc
      return .call [mkFnRefBindStaticSentinel clsNm w.mangledName] true []
    | [] => throw s!"{ctxDesc}: no static method '{mCls}::{methNm}' matches cpp0::function_ref"
    | _ => throw s!"{ctxDesc}: ambiguous static method '{mCls}::{methNm}' for cpp0::function_ref"
  | _ =>
    let some callableCls := cppClassOfType? sym srcVal.ty
      | throw s!"{ctxDesc}: cannot convert {repr srcVal.ty} to cpp0::function_ref"
    let some ci := sym.classes.get? callableCls
      | throw s!"{ctxDesc}: unknown callable class '{callableCls}' for cpp0::function_ref"
    if let some invMis := ci.methods.get? "__invoke" then
      let invHits := invMis.filter fun mi =>
        fnPtrSigsMatch sym retTy paramTys mi.retTy (mi.params.map (·.ty))
      if let [invMi] := invHits then
        validateFnTargetForSig sym invMi.mangledName retTy paramTys ctxDesc
        return .call [mkFnRefBindStaticSentinel clsNm invMi.mangledName] true []
    let opMi ← selectFnRefOpCall sym enclosingCls? callableCls srcVal.isConst src.isLVal
      retTy paramTys ctxDesc
    if src.isLVal then
      if !src.isMemBacked then
        throw s!"{ctxDesc}: callable '{callableCls}' must be memory-backed for cpp0::function_ref"
      return .call [mkFnRefBindObjSentinel clsNm callableCls opMi.mangledName srcVal.isConst]
        true [src.expr]
    else
      let isCallArg :=
        (ctxDesc.splitOn "argument").length > 1 && (ctxDesc.splitOn "constructor").length == 1
      if !isCallArg then
        throw (s!"{ctxDesc}: cannot bind cpp0::function_ref to temporary capturing callable " ++
          "(bind to a local variable first, or pass directly as a call argument)")
      return .call [mkFnRefBindTempSentinel clsNm callableCls opMi.mangledName] true [src.expr]

/-- Validate move-only / non-copyable RAII rules when initializing or passing by value into
non-reference type `dstTy` from `src`. -/
public def checkValueInitMoveCopy (sym : SymbolTable) (dstTy : QualType) (src : TypedExpr)
    (ctxDesc : String) : Except String Unit := do
  if dstTy.isAnyRef then return ()
  if stdTyIsMoveOnlyRaii sym dstTy then
    if src.expr matches .ternary _ _ _ then
      throw "ternary '?:' on move-only optional/expected is unsupported (use an if/else statement)"
    if src.isLVal then
      throw s!"{ctxDesc}: cannot copy move-only optional/expected (use std::move(...))"
    else if src.ty.stripRef.isConst then
      throw s!"{ctxDesc}: cannot move from const optional/expected"
    return ()
  let cls? := match dstTy.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      if sym.classes.contains nm then some nm else none
    | _ => none
  if let some cls := cls? then
    if let some ci := sym.classes.get? cls then
      let copyableReg := (ci.kind matches .regHandle _) && ci.hasCopyCtor
      if (src.expr matches .ternary _ _ _) && ci.isMoveSensitive && !copyableReg then
        throw (s!"ternary '?:' on move-only/RAII class '{cls}' is unsupported " ++
          "(use an if/else statement)")
      let needsDtor := ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor
      let hasDelCopy := ci.ctors.any fun c =>
        c.isDeleted && c.params.length == 1 && !c.params.head!.ty.isRValRef
      let nonCopy := !copyableReg && (ci.isMoveOnly || needsDtor || hasDelCopy)
      if src.isLVal then
        if !copyableReg then
          if needsDtor && !ci.hasMoveCtor && !ci.isMoveOnly then
            throw (s!"{ctxDesc}: class '{cls}' has a destructor and is non-copyable in C++0 " ++
              "(pass by 'T &' / 'T *' instead of copying by value)")
          if hasDelCopy && !ci.hasMoveCtor && !ci.isMoveOnly then
            throw s!"{ctxDesc}: class '{cls}' has a deleted copy constructor and cannot be copied"
          if nonCopy then
            throw (s!"{ctxDesc}: cannot copy move-only type '{cls}' " ++
              "(copy constructor is deleted; use std::move(...))")
      else
        if nonCopy && src.ty.stripRef.isConst then
          throw s!"{ctxDesc}: cannot move from const '{cls}'"
        let isDirectCtorPrval := match src.expr with
          | .call [fn] _ _ => fn.endsWith "__val" || fn.endsWith "__sroa"
          | _ => false
        if !isDirectCtorPrval && nonCopy && !ci.hasMoveCtor then
          throw s!"{ctxDesc}: class '{cls}' has deleted copy and no move constructor"

/-- Validate move-only / non-copyable RAII rules when assigning `src` into lvalue `dstTy`. -/
public def checkValueAssignMoveCopy (sym : SymbolTable) (dstTy : QualType) (op? : Option BinOp)
    (src : TypedExpr) (ctxDesc : String) : Except String Unit := do
  if stdTyIsMoveOnlyRaii sym dstTy then
    if op?.isSome then
      throw s!"{ctxDesc}: compound assignment is disallowed on move-only optional/expected"
    if src.expr matches .ternary _ _ _ then
      throw "ternary '?:' on move-only optional/expected is unsupported (use an if/else statement)"
    if src.isLVal then
      throw s!"{ctxDesc}: cannot copy-assign move-only optional/expected (use std::move(...))"
    else if src.ty.stripRef.isConst then
      throw s!"{ctxDesc}: cannot move-assign from const optional/expected"
    return ()
  let cls? := match dstTy.stripRef.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      if sym.classes.contains nm then some nm else none
    | _ => none
  if let some cls := cls? then
    if let some ci := sym.classes.get? cls then
      if (src.expr matches .ternary _ _ _) && ci.isMoveSensitive && !ci.isCopyableRegHandle then
        throw (s!"ternary '?:' on move-only/RAII class '{cls}' is unsupported " ++
          "(use an if/else statement)")
      let needsDtor := ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor
      let copyAssignReg := (ci.kind matches .regHandle _) && ci.hasCopyAssign
      if ci.isMoveOnly || ci.hasDeletedCopyAssign || needsDtor || ci.hasMoveAssign ||
          copyAssignReg then
        if op?.isSome then
          throw s!"{ctxDesc}: compound assignment is disallowed on '{cls}'"
        if src.isLVal then
          if !copyAssignReg then
            if needsDtor && !ci.hasMoveAssign && !ci.isMoveOnly then
              throw (s!"{ctxDesc}: class '{cls}' has a destructor and is non-copyable in C++0 " ++
                "(pass by 'T &' / 'T *' instead of copying by value)")
            if ci.isMoveOnly || ci.hasDeletedCopyAssign || needsDtor then
              throw (s!"{ctxDesc}: cannot copy-assign move-only type '{cls}' " ++
                "(copy assignment is deleted; use std::move(...))")
        else if !copyAssignReg then
          if (ci.isMoveOnly || needsDtor) && src.ty.stripRef.isConst then
            throw s!"{ctxDesc}: cannot move-assign from const '{cls}'"
          if (ci.isMoveOnly || needsDtor) && !ci.hasMoveAssign then
            throw s!"{ctxDesc}: move assignment is deleted or unavailable for '{cls}'"

private def derivedAddedFieldsHaveWritableOrInt (sym : SymbolTable)
    (subCls baseCls : String) : Bool :=
  match sym.classes.get? subCls with
  | none => true
  | some ci =>
    let addedClss := (subCls :: ci.ancestors).takeWhile (· != baseCls)
    addedClss.any fun cNm =>
      match sym.classes.get? cNm with
      | none => true
      | some aci =>
        aci.fields.any fun f =>
          f.name != "__base" && (f.isMutable || qualTypeHasWritableOrInt sym f.ty)

private def sameOrUpcastConstCompat (sym : SymbolTable) (isReinterpret : Bool)
    (s t : QualType) : Bool :=
  let sTy := unwrapUnscopedEnum sym s.ty
  let tTy := unwrapUnscopedEnum sym t.ty
  if sTy == tTy then true
  else if isReinterpret then false
  else match cppClassOfType? sym sTy, cppClassOfType? sym tTy with
    | some sc, some tc =>
      isDerivedFrom sym sc tc ||
      (isDerivedFrom sym tc sc && !qualTypeHasMutableField sym t &&
        !(qualTypeHasConstPointee sym s &&
          derivedAddedFieldsHaveWritableOrInt sym tc sc))
    | _, _ => false

private partial def checkConstToNestedPtr (sym : SymbolTable) (src : QualType) (tgtIn : QualType)
    (kind : String) : Except String Unit := do
  if !tgtIn.isConst then
    throw (s!"{kind}: cannot cast const pointer to {repr src} into pointer to " ++
      s!"non-const pointer target {repr tgtIn}")
  if qualTypeHasMutableOrPtrToMutable sym tgtIn then
    throw (s!"{kind}: cannot cast const pointer to {repr src} into nested pointer to " ++
      s!"{repr tgtIn} containing a 'mutable' field")
  if let .ptr t2 := tgtIn.ty then
    checkConstToNestedPtr sym src t2 kind

private partial def checkPtrMutableCastCompat (sym : SymbolTable) (isReinterpret : Bool)
    (s t : QualType) (kind : String) : Except String Unit := do
  match s.ty, t.ty with
  | .ptr s2, .ptr t2 =>
    checkPtrMutableCastCompat sym isReinterpret s2 t2 kind
  | _, .ptr t2 =>
    if s.isConst then
      checkConstToNestedPtr sym s t2 kind
    else if qualTypeHasConstPointee sym s &&
        (!t2.isConst || qualTypeHasMutableOrPtrToMutable sym t2) then
      throw (s!"{kind}: cannot cast pointer to {repr s} containing a 'const' pointee " ++
        s!"into pointer to writable target {repr t2}")
  | _, _ =>
    if s.isConst && qualTypeHasMutableOrPtrToMutable sym t &&
        !sameOrUpcastConstCompat sym isReinterpret s t then
      throw (s!"{kind}: cannot cast const pointer to {repr s} into pointer to " ++
        s!"{repr t} containing a 'mutable' or writable field")
    if qualTypeHasConstPointee sym s && qualTypeHasWritableOrInt sym t &&
        !sameOrUpcastConstCompat sym isReinterpret s t then
      throw (s!"{kind}: cannot cast pointer to {repr s} containing a 'const' pointee " ++
        s!"into unrelated pointer to {repr t} containing writable or integer fields")

/-- Verify that `src` can initialize/assign/pass into a target of type `target`. -/
public partial def checkAssignCompat (sym : SymbolTable) (target : QualType) (src : TypedExpr)
    (ctxDesc : String) (abiOverride? : Option RefAbi := none)
    (enclosingCls? : Option String := none) (allowConstPtrInt : Bool := false) :
    Except String Unit := do
  if src.fromConstPtrInt && !allowConstPtrInt then
    throw (s!"{ctxDesc}: cannot pass, store, or return integer derived from 'const' " ++
      "pointer (breaks immutable safety)")
  let srcVal := src.ty.stripRef
  let srcTy := unwrapUnscopedEnum sym srcVal.ty
  let tgtTy := unwrapUnscopedEnum sym target.ty
  match tgtTy with
  | .ref inner =>
    if !inner.isConst then
      if !src.isLVal then
        throw s!"{ctxDesc}: cannot bind non-const reference 'T &' to rvalue"
      if srcVal.isConst then
        throw s!"{ctxDesc}: cannot bind non-const reference 'T &' to const object"
      if !src.isMemBacked then
        throw (s!"{ctxDesc}: cannot bind mutable reference 'T &' to non-memory local " ++
          "(C0 has no stack alloca; pass caller-owned memory)")
      let innerTy := unwrapUnscopedEnum sym inner.ty
      let upOk := match cppClassOfType? sym srcTy, cppClassOfType? sym innerTy with
        | some sc, some tc => isDerivedFrom sym sc tc
        | _, _ => false
      if srcTy != innerTy && !upOk then
        throw (s!"{ctxDesc}: incompatible types binding 'T &': " ++
          s!"expected {repr innerTy}, got {repr srcTy}")
    else
      let baseAbi := refAbiOf sym true false inner.ty
      let effAbi := abiOverride?.getD baseAbi
      match effAbi with
      | .valueReg =>
        let innerTy := unwrapUnscopedEnum sym inner.ty
        let upOk := match cppClassOfType? sym srcTy, cppClassOfType? sym innerTy with
          | some sc, some tc => isStrictDerivedOf sym sc tc
          | _, _ => false
        if upOk then
          pure ()
        else
          checkAssignCompat sym { inner with isConst := false } src ctxDesc none enclosingCls?
      | .memPtr =>
        if !src.isMemBacked then
          if baseAbi == .memPtr then
            throw s!"{ctxDesc}: cannot bind 'const T &' for >8B aggregate to non-memory temporary"
          else
            throw s!"{ctxDesc}: cannot bind memory-backed 'const T &' to non-memory argument"
        let innerTy := unwrapUnscopedEnum sym inner.ty
        let upOk := match cppClassOfType? sym srcTy, cppClassOfType? sym innerTy with
          | some sc, some tc => isDerivedFrom sym sc tc
          | _, _ => false
        if srcTy != innerTy && !upOk then
          throw (s!"{ctxDesc}: incompatible types binding 'const T &': " ++
            s!"expected {repr innerTy}, got {repr srcTy}")
  | .rvalRef inner =>
    if src.isLVal then
      throw s!"{ctxDesc}: cannot bind rvalue reference 'T &&' to lvalue (use std::move)"
    if !inner.isConst && srcVal.isConst then
      throw s!"{ctxDesc}: cannot bind non-const rvalue reference 'T &&' to const object"
    let innerTy := unwrapUnscopedEnum sym inner.ty
    if srcTy != innerTy then
      if isArithCppTy innerTy && isArithCppTy srcTy then
        pure ()
      else
        throw (s!"{ctxDesc}: incompatible types binding 'T &&': " ++
          s!"expected {repr innerTy}, got {repr srcTy}")
  | .ptr tgtInner =>
    match srcTy with
    | .nullptrTy => pure ()
    | .ptr srcInner =>
      checkPtrConstCompat srcInner tgtInner ctxDesc
      checkPtrMutableCastCompat sym false srcInner tgtInner ctxDesc
      let sBase := stripNestedPtrConst sym srcInner.ty
      let tBase := stripNestedPtrConst sym tgtInner.ty
      let upOk := match cppClassOfType? sym sBase, cppClassOfType? sym tBase with
        | some sc, some tc => isDerivedFrom sym sc tc
        | _, _ => false
      if sBase != .void && tBase != .void && sBase != tBase && !upOk then
        throw s!"{ctxDesc}: incompatible pointer types {repr srcInner.ty} * -> {repr tgtInner.ty} *"
    | .array elemInner _ =>
      let effElem := qualTypePropagateConst srcVal.isConst elemInner
      checkPtrConstCompat effElem tgtInner ctxDesc
      checkPtrMutableCastCompat sym false effElem tgtInner ctxDesc
      let sBase := stripNestedPtrConst sym elemInner.ty
      let tBase := stripNestedPtrConst sym tgtInner.ty
      if tBase != .void && sBase != tBase then
        throw (s!"{ctxDesc}: incompatible array-to-pointer conversion " ++
          s!"{repr elemInner.ty}[] -> {repr tgtInner.ty} *")
    | _ =>
      throw s!"{ctxDesc}: cannot convert non-pointer {repr srcTy} to pointer type"
  | .fnPtr retTy paramTys =>
    let _ ← tryCoerceToFnPtr sym retTy paramTys src ctxDesc enclosingCls?
    pure ()
  | _ =>
    if let some (frCls, frRet, frPs) := lookupFnRefSig? sym target then
      let _ ← tryCoerceToFnRef sym frCls frRet frPs src ctxDesc enclosingCls?
      return
    if srcTy == .nullptrTy then
      throw s!"{ctxDesc}: cannot convert 'nullptr' to non-pointer type {repr tgtTy}"
    if let some eTgt := scopedEnumInfo? sym tgtTy then
      if srcTy != tgtTy then
        throw (s!"{ctxDesc}: cannot implicitly convert {repr srcTy} to scoped enum " ++
          s!"'{eTgt.canonName}' (use static_cast)")
      return
    if let some eSrc := scopedEnumInfo? sym srcTy then
      throw (s!"{ctxDesc}: cannot implicitly convert scoped enum '{eSrc.canonName}' to " ++
        s!"{repr tgtTy} (use static_cast)")
    if isArithCppTy tgtTy && isArithCppTy srcTy then
      pure ()
    else if tgtTy == srcTy then
      pure ()
    else
      if let (some sc, some tc) := (cppClassOfType? sym srcTy, cppClassOfType? sym tgtTy) then
        if isStrictDerivedOf sym sc tc then
          throw (s!"{ctxDesc}: object slicing from '{sc}' to base class '{tc}' is forbidden " ++
            "in C++0 (pass by pointer or reference)")
      throw s!"{ctxDesc}: incompatible types: expected {repr tgtTy}, got {repr srcTy}"

/-- Check assignment compatibility and return the coerced expression (rewriting `nullptr`,
stateless lambdas, overloaded function symbols, reference upcast `.__base` projections, and
null-safe pointer upcast casts for strict C99 compatibility). -/
public def coerceAssignCompat (sym : SymbolTable) (target : QualType) (src : TypedExpr)
    (ctxDesc : String) (abiOverride? : Option RefAbi := none)
    (enclosingCls? : Option String := none) (allowConstPtrInt : Bool := false) :
    Except String CppExpr := do
  match target.ty with
  | .fnPtr retTy paramTys =>
    tryCoerceToFnPtr sym retTy paramTys src ctxDesc enclosingCls?
  | .ref inner =>
    if inner.isConst then
      if let .fnPtr retTy paramTys := inner.ty then
        if abiOverride?.getD (refAbiOf sym true false inner.ty) == .valueReg then
          return ← tryCoerceToFnPtr sym retTy paramTys src ctxDesc enclosingCls?
    checkAssignCompat sym target src ctxDesc abiOverride? enclosingCls? false
    let srcTy := unwrapUnscopedEnum sym src.ty.stripRef.ty
    let innerTy := unwrapUnscopedEnum sym inner.ty
    if inner.isConst && abiOverride?.getD (refAbiOf sym true false inner.ty) == .valueReg then
      if let (.ptr srcInner, .ptr tgtInner) := (srcTy, innerTy) then
        let sBase := stripNestedPtrConst sym srcInner.ty
        let tBase := stripNestedPtrConst sym tgtInner.ty
        if let (some sc, some tc) := (cppClassOfType? sym sBase, cppClassOfType? sym tBase) then
          if isStrictDerivedOf sym sc tc then
            return .cast (QualType.plain (.ptr tgtInner)) src.expr
    if let (some sc, some tc) := (cppClassOfType? sym srcTy, cppClassOfType? sym innerTy) then
      if isStrictDerivedOf sym sc tc then
        return projectExprToBase sym src.expr sc tc
    pure src.expr
  | .ptr tgtInner =>
    checkAssignCompat sym target src ctxDesc abiOverride? enclosingCls? false
    let srcTy := unwrapUnscopedEnum sym src.ty.stripRef.ty
    if let .ptr srcInner := srcTy then
      let sBase := stripNestedPtrConst sym srcInner.ty
      let tBase := stripNestedPtrConst sym tgtInner.ty
      if let (some sc, some tc) := (cppClassOfType? sym sBase, cppClassOfType? sym tBase) then
        if isStrictDerivedOf sym sc tc then
          return .cast (QualType.plain (.ptr tgtInner)) src.expr
    pure src.expr
  | _ =>
    if let some (frCls, frRet, frPs) := lookupFnRefSig? sym target then
      return ← tryCoerceToFnRef sym frCls frRet frPs src ctxDesc enclosingCls?
    checkAssignCompat sym target src ctxDesc abiOverride? enclosingCls? allowConstPtrInt
    pure src.expr

public def checkCastCompat (sym : SymbolTable) (kind : String) (isReinterpret : Bool)
    (tgt : QualType) (src : TypedExpr) (enclosingCls? : Option String := none) :
    Except String Unit := do
  let srcVal := src.ty.stripRef
  let srcTy := unwrapUnscopedEnum sym srcVal.ty
  let tgtTy := unwrapUnscopedEnum sym tgt.ty
  match srcTy, tgtTy with
  | .ptr srcIn, .ptr tgtIn =>
    checkPtrConstCompat srcIn tgtIn kind
    checkPtrMutableCastCompat sym isReinterpret srcIn tgtIn kind
    if !isReinterpret && kind == "static_cast" then
      let sb := unwrapUnscopedEnum sym srcIn.ty
      let tb := unwrapUnscopedEnum sym tgtIn.ty
      let relOk := match cppClassOfType? sym sb, cppClassOfType? sym tb with
        | some sc, some tc => isDerivedFrom sym sc tc || isDerivedFrom sym tc sc
        | _, _ => false
      if sb != .void && tb != .void && sb != tb && !relOk then
        throw (s!"static_cast cannot convert unrelated pointers {repr sb} * -> {repr tb} * " ++
          "(use reinterpret_cast)")
  | .array elemIn _, .ptr tgtIn =>
    let effElem := qualTypePropagateConst srcVal.isConst elemIn
    checkPtrConstCompat effElem tgtIn kind
    checkPtrMutableCastCompat sym isReinterpret effElem tgtIn kind
    if !isReinterpret && kind == "static_cast" then
      let sb := unwrapUnscopedEnum sym effElem.ty
      let tb := unwrapUnscopedEnum sym tgtIn.ty
      let relOk := match cppClassOfType? sym sb, cppClassOfType? sym tb with
        | some sc, some tc => isDerivedFrom sym sc tc || isDerivedFrom sym tc sc
        | _, _ => false
      if sb != .void && tb != .void && sb != tb && !relOk then
        throw (s!"static_cast cannot convert unrelated pointers {repr sb} * -> {repr tb} * " ++
          "(use reinterpret_cast)")
  | _, .ref tgtIn | _, .rvalRef tgtIn =>
    if srcVal.isConst && !tgtIn.isConst then
      throw s!"{kind}: cannot cast const object to non-const reference"
    if srcVal.isConst && qualTypeHasMutableOrPtrToMutable sym tgtIn &&
        !sameOrUpcastConstCompat sym isReinterpret srcVal tgtIn then
      throw (s!"{kind}: cannot cast const object of {repr srcVal} to reference to " ++
        s!"{repr tgtIn} containing a 'mutable' or writable field")
    if qualTypeHasConstPointee sym srcVal && qualTypeHasWritableOrInt sym tgtIn &&
        !sameOrUpcastConstCompat sym isReinterpret srcVal tgtIn then
      throw (s!"{kind}: cannot cast object of {repr srcVal} containing a 'const' pointee " ++
        s!"to unrelated reference to {repr tgtIn} containing writable or integer fields")
    match srcTy, unwrapUnscopedEnum sym tgtIn.ty with
    | .ptr s2, .ptr t2 =>
      checkPtrConstCompat s2 t2 kind
      checkPtrMutableCastCompat sym isReinterpret s2 t2 kind
    | _, .ptr t2 =>
      if srcVal.isConst then checkConstToNestedPtr sym srcVal t2 kind
    | _, _ => pure ()
  | .nullptrTy, .ptr _ => pure ()
  | .nullptrTy, .fnPtr _ _ =>
    if isReinterpret then
      throw "reinterpret_cast cannot convert 'nullptr' to function pointer (use static_cast)"
    pure ()
  | .nullptrTy, _ =>
    throw s!"{kind}: cannot cast 'nullptr' to non-pointer type {repr tgtTy}"
  | _, .fnPtr retTy paramTys =>
    if isReinterpret then
      if let .fnPtr sRet sPs := srcTy then
        if !fnPtrSigsMatch sym retTy paramTys sRet sPs then
          throw (s!"reinterpret_cast: incompatible function pointer types: " ++
            s!"expected {repr (CppType.fnPtr retTy paramTys)}, got {repr srcTy}")
      else
        throw s!"reinterpret_cast unsupported for {repr srcTy} -> function pointer"
    else
      let _ ← tryCoerceToFnPtr sym retTy paramTys src kind enclosingCls?
  | .fnPtr _ _, _ =>
    throw s!"{kind}: cannot cast function pointer to {repr tgtTy}"
  | .ptr _, .int _ 64 | .array _ _, .int _ 64 | .int _ 64, .ptr _ =>
    if kind == "static_cast" then
      throw "static_cast cannot convert between pointer and integer (use reinterpret_cast)"
  | .ptr _, .int _ _ | .array _ _, .int _ _ | .int _ _, .ptr _ =>
    if kind == "static_cast" then
      throw "static_cast cannot convert between pointer and integer (use reinterpret_cast)"
    else if isReinterpret then
      throw "reinterpret_cast between pointer and integer requires 64-bit integer (u64/i64)"
  | .ptr _, .enumTag _ _ | .array _ _, .enumTag _ _ | .enumTag _ _, .ptr _ =>
    throw s!"{kind}: cannot convert between pointer/array and scoped enum type"
  | _, _ =>
    if isReinterpret then
      if !(isIntCppTy srcTy && isIntCppTy tgtTy) then
        throw s!"reinterpret_cast unsupported for {repr srcTy} -> {repr tgtTy}"
    else if tgtTy == .void || srcTy == tgtTy then
      pure ()
    else if (srcTy matches .ptr _ | .array _ _) && tgtTy == .bool then
      pure ()
    else if (isArithCppTy srcTy || (srcTy matches .enumTag _ _)) &&
            (isArithCppTy tgtTy || (tgtTy matches .enumTag _ _)) then
      pure ()
    else
      if let some sc := cppClassOfType? sym srcTy then
        if (sym.classes.get? sc).any (·.isMoveSensitive) then
          throw s!"{kind}: cannot cast move-only/RAII class '{sc}' to {repr tgtTy}"
      throw s!"{kind}: cannot convert {repr srcTy} to {repr tgtTy}"

end LeanQbe.T.Frontend.C0.Cpp
