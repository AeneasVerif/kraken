/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.Abi16B
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrepSummary
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Pre-Pass-3 Scope-Aware Type Inference & `function_ref` Prep (`Cpp.StackAllocPrepInfer`)

Extracted from `StackAllocPrep.lean` so every C++0 module stays compact:
* Shared `cpp0::function_ref` sentinel, hierarchy lookup, and alias-scan helpers.
* `PrepScope`: namespace, `using`, enclosing-class, and block-local `typeAlias` scope state.
* Scope-aware `resolveTypeInPrepScope?`, `lookupClassOfCanonicalQual?`,
  `inferSimpleExprTyInScope?`, `deduceSimpleAutoTyInScope?`, and `bindStructBindLocalTysInScope`,
  preventing shadowed global classes/functions/typedefs from leaking into Pass-2.5 alias checks.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 0. Shared `cpp0::function_ref`, Hierarchy & Alias-Scan Helpers -/

public def fnRefSigMethName : String := "__fnref_sig"
public def fnRefCtorSentinelPfx : String := "__cpp0_fnref_ctor__:"
public def fnRefCallSentinelPfx : String := "__cpp0_fnref_call__:"
public def fnRefBindNullPfx : String := "__cpp0_fnref_bind_null__:"
public def fnRefBindStaticPfx : String := "__cpp0_fnref_bind_static__:"
public def fnRefBindObjPfx : String := "__cpp0_fnref_bind_obj__:"
public def fnRefBindTempPfx : String := "__cpp0_fnref_bind_temp__:"

public def mkFnRefCtorSentinel (cls : String) : String := s!"{fnRefCtorSentinelPfx}{cls}"
public def mkFnRefCallSentinel (cls : String) : String := s!"{fnRefCallSentinelPfx}{cls}"
public def mkFnRefBindNullSentinel (cls : String) : String := s!"{fnRefBindNullPfx}{cls}"
public def mkFnRefBindStaticSentinel (cls tgt : String) : String
    := s!"{fnRefBindStaticPfx}{cls}:{tgt}"
public def mkFnRefBindObjSentinel (cls callableCls opCallMangled : String) (isConst : Bool) : String
    :=
  s!"{fnRefBindObjPfx}{cls}:{callableCls}:{opCallMangled}:{if isConst then "1" else "0"}"
public def mkFnRefBindTempSentinel (cls callableCls opCallMangled : String) : String :=
  s!"{fnRefBindTempPfx}{cls}:{callableCls}:{opCallMangled}"

/-- Recognize whether `qt` names a synthesized `__cpp0_fnref_*` handle struct. -/
public def isFnRefStructQual (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .structTag [cls] _ | .named [cls] _ => cls.startsWith fnRefClsPrefix
  | _ => false

/-- Recognize a synthesized `struct __cpp0_fnref_<sigKey>` type in `sym`, returning
`(clsName, retTy, paramTys)` from its marker `__fnref_sig` method. -/
public def lookupFnRefSig? (sym : SymbolTable) (qt : QualType) :
    Option (String × QualType × List QualType) :=
  match qt.stripRef.ty with
  | .structTag [cls] _ | .named [cls] _ =>
    if cls.startsWith fnRefClsPrefix then
      match sym.classes.get? cls with
      | some ci =>
        match ci.methods.get? fnRefSigMethName with
        | some [mi] => some (cls, mi.retTy, mi.params.map (·.ty))
        | _ => none
      | none => none
    else none
  | _ => none

/-- Walk `clsCanon` and its single-inheritance ancestors to find `(declCls, declCi, overloads)`
for member function `meth`. -/
public def lookupMethodsInHierarchyPrep (sym : SymbolTable) (clsCanon meth : String) :
    Option (String × ClassInfo × List MethodInfo) := do
  let ci ← sym.classes.get? clsCanon
  for anc in clsCanon :: ci.ancestors do
    if let some ancCi := sym.classes.get? anc then
      let cands := ancCi.methods.getD meth []
      if !cands.isEmpty then
        return (anc, ancCi, cands)
  none

/-- Select and validate the `operator()` (`__op_call`) overload on `callableCls` for binding to
`cpp0::function_ref<retTy(paramTys...)>`, enforcing member access, `= delete`, pure-virtual
devirtualization safety, and non-const preference over const twins on non-const objects. -/
public def selectFnRefOpCall (sym : SymbolTable) (enclosingCls? : Option String) (callableCls
    : String)
    (srcIsConst srcIsLVal : Bool) (retTy : QualType) (paramTys : List QualType)
    (ctxDesc : String) : Except String MethodInfo := do
  let some ci := sym.classes.get? callableCls
    | throw s!"{ctxDesc}: unknown callable class '{callableCls}' for cpp0::function_ref"
  let some (declCls, _, callCands) := lookupMethodsInHierarchyPrep sym callableCls "__op_call"
    | throw (s!"{ctxDesc}: callable '{callableCls}' has no matching 'operator()' " ++
        "for cpp0::function_ref")
  let sigHits := callCands.filter fun mi =>
    fnPtrSigsMatch sym retTy paramTys mi.retTy (mi.params.map (·.ty))
  let usable := if srcIsConst then sigHits.filter (·.isConst) else sigHits
  let opMi ← match usable with
    | [] =>
      if !sigHits.isEmpty && srcIsConst then
        throw (s!"{ctxDesc}: cannot bind const callable '{callableCls}' with non-const " ++
          "'operator()' to cpp0::function_ref")
      throw (s!"{ctxDesc}: callable '{callableCls}' has no matching 'operator()' " ++
        "for cpp0::function_ref")
    | [m] => pure m
    | [m1, m2] =>
      if !srcIsConst && m1.isConst != m2.isConst then
        pure (if !m1.isConst then m1 else m2)
      else
        throw (s!"{ctxDesc}: ambiguous 'operator()' overload on '{callableCls}' " ++
          "for cpp0::function_ref")
    | _ =>
      throw (s!"{ctxDesc}: ambiguous 'operator()' overload on '{callableCls}' " ++
        "for cpp0::function_ref")
  checkMemberAccess sym enclosingCls? declCls opMi.access s!"method '{declCls}::operator()'"
  if (sym.fnByMangled.get? opMi.mangledName).map (·.isDeleted) == some true then
    throw s!"{ctxDesc}: cannot bind deleted 'operator()' of '{declCls}' to cpp0::function_ref"
  let canVirt :=
    srcIsLVal && ci.isPolymorphic && opMi.isVirtual && !ci.isFinal && !opMi.isFinal &&
      opMi.vtableName.isSome
  if opMi.isPureVirtual && !canVirt then
    throw s!"{ctxDesc}: cannot bind pure virtual '{declCls}::operator()' to cpp0::function_ref"
  pure opMi

/-- Compare two parameter lists modulo top-level `const` qualifiers. -/
public def paramDeclsMatchPrep (a b : List ParamDecl) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) =>
    { pa.ty with isConst := false } == { pb.ty with isConst := false }

def shortSymNamePrep (nm : String) : String :=
  (nm.splitOn "__").getLastD nm

public partial def unwrapCastTypedefPrep (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) : Option QualType :=
  if fuel == 0 then none
  else match qt.ty with
  | .named p isG =>
    let nm := manglePath p
    match sym.typedefs.get? nm with
    | some tgt => unwrapCastTypedefPrep sym { tgt with isConst := qt.isConst || tgt.isConst }
        (fuel - 1)
    | none =>
      if isG then some qt
      else match sym.typedefs.toList.find? (fun (k, _) => keyMatchesPathPrep p false k) with
        | some (_, tgt) =>
          unwrapCastTypedefPrep sym { tgt with isConst := qt.isConst || tgt.isConst } (fuel - 1)
        | none => some qt
  | _ => some qt

/-- True iff `e` lets bare `this` escape (beyond direct `this->field` / `this->meth(...)`). -/
public partial def exprHasBareThisEscape : CppExpr → Bool
  | .thisExpr => true
  | .arrow .thisExpr _ => false
  | .arrowMethodCall .thisExpr _ as => as.any exprHasBareThisEscape
  | e => AstMap.anyExprChildren exprHasBareThisEscape e

/-- True iff `s` lets bare `this` escape (beyond direct `this->field` / `this->meth(...)`). -/
public partial def stmtHasBareThisEscape (s : CppStmt) : Bool :=
  AstMap.anyStmtChildren exprHasBareThisEscape (fun _ => false) stmtHasBareThisEscape s

/-! ## 1. Scope-Aware Pre-Pass-3 Type & Expression Inference (`P0-6`) -/

/-- Lexical scope state tracked during pre-Pass-3 scans (`ConstRefAlias`). -/
public structure PrepScope : Type where
  curNs : List String := []
  curUsings : ScopeUsings := {}
  localAliases : Std.HashMap String QualType := {}
  unresolvedAliases : Std.HashSet String := {}
  enclosingCls? : Option String := none
  deriving Inhabited

public def clsScopeUsingsPrep (sym : SymbolTable) (ci : ClassInfo) : ScopeUsings :=
  let baseU := sym.activeUsings ci.nsPath
  let mergedAliases := (ci.ancestors.reverse ++ [ci.canonName]).foldl (fun acc anc =>
    match sym.classes.get? anc with
    | some aci => aci.typeAliases.toList.foldl (fun m (k, v) => m.insert k v) acc
    | none => acc) ({} : Std.HashMap String QualType)
  baseU.merge { typeAliases := mergedAliases }

public def prepScopeForClass (sym : SymbolTable) (ci : ClassInfo) : PrepScope := {
  curNs := ci.nsPath
  curUsings := clsScopeUsingsPrep sym ci
  enclosingCls? := some ci.canonName
}

public def prepScopeForFn (sym : SymbolTable) (fnName : String) : PrepScope :=
  let ns := sym.fnEnclosingNs.getD fnName []
  { curNs := ns, curUsings := sym.fnScopeUsings.getD fnName (sym.activeUsings ns) }

private partial def qualMentionsUnresolvedAlias (unres : Std.HashSet String)
    (qt : QualType) : Bool :=
  match qt.ty with
  | .named [nm] false | .structTag [nm] false | .unionTag [nm] false | .enumTag [nm] false =>
    unres.contains nm
  | .ptr e | .ref e | .rvalRef e | .array e _ | .arrayExpr e _ | .optional e | .span e
  | .uniquePtr e | .boringArray e | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualMentionsUnresolvedAlias unres e
  | .expected ok err =>
    qualMentionsUnresolvedAlias unres ok || qualMentionsUnresolvedAlias unres err
  | .tuple ts => ts.any (qualMentionsUnresolvedAlias unres)
  | .fnPtr rt ps =>
    qualMentionsUnresolvedAlias unres rt || ps.any (qualMentionsUnresolvedAlias unres)
  | .anonAggregate _ flds => flds.any fun f => qualMentionsUnresolvedAlias unres f.ty
  | _ => false

/-- Resolve an unresolved AST `QualType` in `sc`, returning `none` (fail-closed) on ambiguity,
unresolved local aliases, or lookup errors. -/
public def resolveTypeInPrepScope? (sym : SymbolTable) (sc : PrepScope) (qt : QualType) :
    Option QualType :=
  if !sc.unresolvedAliases.isEmpty && qualMentionsUnresolvedAlias sc.unresolvedAliases qt then
    none
  else
    match resolveTypeInScope sym sc.curNs sc.curUsings qt with
    | .ok rty => some rty
    | .error _ => none

/-- Update `PrepScope` for a block-scoped `using` directive, symbol import, or type alias. -/
public def applyPrepUsing (sym : SymbolTable) (sc : PrepScope) (u : UsingDecl) : PrepScope :=
  let curU := sc.curUsings
  match u with
  | .namespaceDirective path isG =>
    let tgt :=
      if isG then path
      else
        let cand? := (enclosingNsPrefixes sc.curNs).findSome? fun pfx =>
          let full := pfx ++ path
          let k := manglePath full
          if sym.nsFns.contains k || sym.nsTypes.contains k ||
             sym.nsClasses.contains k || sym.nsEnums.contains k ||
             sym.nsConsts.contains k then some full
          else none
        cand?.getD path
    let nsList := if curU.usingNamespaces.contains tgt then curU.usingNamespaces
      else curU.usingNamespaces ++ [tgt]
    { sc with curUsings := { curU with usingNamespaces := nsList } }
  | .symbolImport path isG =>
    match path.getLast? with
    | none => sc
    | some shortNm =>
      let resolved := resolveSymbolImportPath sym sc.curNs path isG
      { sc with
        curUsings := {
          curU with
          symbolImports := curU.symbolImports.insert shortNm resolved
          localSymbolImports := curU.localSymbolImports.insert shortNm resolved
        } }
  | .typeAlias alias tgt =>
    match resolveTypeInPrepScope? sym sc tgt with
    | some rty =>
      { sc with
        curUsings := { curU with typeAliases := curU.typeAliases.insert alias rty }
        localAliases := sc.localAliases.insert alias rty
        unresolvedAliases := sc.unresolvedAliases.erase alias }
    | none =>
      { sc with
        curUsings := { curU with typeAliases := curU.typeAliases.erase alias }
        localAliases := sc.localAliases.insert alias tgt
        unresolvedAliases := sc.unresolvedAliases.insert alias }

/-- Unwrap exact canonical typedefs on an already-resolved `QualType` without fuzzy suffix
matching across unrelated namespaces. -/
public partial def unwrapCanonicalTypedefPrep? (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) : Option QualType :=
  if fuel == 0 then none
  else match qt.ty with
  | .named [nm] _ =>
    match sym.typedefs.get? nm with
    | some tgt =>
      unwrapCanonicalTypedefPrep? sym { tgt with isConst := qt.isConst || tgt.isConst } (fuel - 1)
    | none => some qt
  | _ => some qt

/-- Exact canonical class lookup on an already-resolved `QualType`. -/
public def lookupClassOfCanonicalQual? (sym : SymbolTable) (qt : QualType) : Option ClassInfo :=
  (unwrapCanonicalTypedefPrep? sym qt.stripRef).bind fun u =>
    match u.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ => sym.classes.get? nm
    | _ => none

public def lookupClassInfoInScope? (sym : SymbolTable) (sc : PrepScope) (p : List String)
    (isG : Bool := false) : Option ClassInfo :=
  (resolveTypeInPrepScope? sym sc (QualType.plain (.named p isG))).bind
    (lookupClassOfCanonicalQual? sym)

def lookupClassInfoByPath? (sym : SymbolTable) (p : List String) : Option ClassInfo :=
  let key := manglePath p
  match sym.classes.get? key with
  | some ci => some ci
  | none =>
    match p.getLast? with
    | some raw =>
      match sym.classes.toList.filterMap fun (_, ci) =>
          if ci.rawName == raw then some ci else none with
      | [ci] => some ci
      | _ => none
    | none => none

public def lookupClassOfQualPrep? (sym : SymbolTable) (qt : QualType) : Option ClassInfo :=
  match qt.stripRef.ty with
  | .structTag p _ | .unionTag p _ | .named p _ => lookupClassInfoByPath? sym p
  | _ => none

public def lookupFieldTyInClass? (sym : SymbolTable) (ci : ClassInfo) (fld : String) :
    Option QualType :=
  (ci.canonName :: ci.ancestors).findSome? fun anc =>
    (sym.classes.get? anc).bind fun aci =>
      (aci.fields.find? fun f => f.name == fld && f.name != "__base").map (·.ty)

private def uniqueRetTy? (rts : List QualType) : Option QualType :=
  match rts with
  | [] => none
  | rt :: rest => if rest.all (· == rt) then some rt else none

private def callableRetTyCanonical? (sym : SymbolTable) (calleeTy : QualType) : Option QualType :=
  if let some (_, rt, _) := lookupFnRefSig? sym calleeTy then some rt
  else if let some (rt, _) := isFnRefType? calleeTy.stripRef then some rt
  else match calleeTy.stripRef.ty with
    | .fnPtr rt _ => some rt
    | _ =>
      (lookupClassOfCanonicalQual? sym calleeTy).bind fun ci =>
        (lookupMethodsInHierarchyPrep sym ci.canonName "__op_call").bind fun (_, _, mis) =>
          uniqueRetTy? (mis.map (·.retTy))

/-- Scope-aware pre-Pass-3 expression type inference. Local variables in `localTys` are expected to
store canonical resolved types; unresolved AST type annotations and function/class paths are
resolved in `sc`, failing closed (`none`) on ambiguity or shadowing errors. -/
public partial def inferSimpleExprTyInScope? (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (e : CppExpr) : Option QualType :=
  match e with
  | .intLit v suf isDec => some (QualType.plain (cppTypeOfC0Int (intLitType v suf isDec)))
  | .floatLit _ => some (QualType.plain .f64)
  | .boolLit _ => some (QualType.plain .bool)
  | .nullptr => some (QualType.plain .nullptrTy)
  | .thisExpr =>
    sc.enclosingCls?.map fun cls =>
      QualType.plain (.ptr (QualType.plain (.structTag [cls] false)))
  | .var nm => localTys.get? nm
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ =>
    resolveTypeInPrepScope? sym sc ty
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ =>
    some (QualType.plain CppType.u64)
  | .stdMove sub => (inferSimpleExprTyInScope? sym sc localTys sub).map (·.stripRef)
  | .ctorCall ty _ =>
    (resolveTypeInPrepScope? sym sc ty).map fun t => { t with isConst := false }
  | .field b fld =>
    (inferSimpleExprTyInScope? sym sc localTys b).bind fun bt =>
      (lookupClassOfCanonicalQual? sym bt).bind fun ci =>
        lookupFieldTyInClass? sym ci fld
  | .arrow p fld =>
    (inferSimpleExprTyInScope? sym sc localTys p).bind fun pt =>
      (unwrapCanonicalTypedefPrep? sym pt.stripRef).bind fun upt =>
        match upt.ty with
        | .ptr inn | .uniquePtr inn =>
          (lookupClassOfCanonicalQual? sym inn).bind fun ci =>
            lookupFieldTyInClass? sym ci fld
        | _ => none
  | .index a _ =>
    (inferSimpleExprTyInScope? sym sc localTys a).bind fun aty =>
      (unwrapCanonicalTypedefPrep? sym aty.stripRef).bind fun uaty =>
        match uaty.ty with
        | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
        | _ => none
  | .unary .deref p =>
    (inferSimpleExprTyInScope? sym sc localTys p).bind fun pt =>
      (unwrapCanonicalTypedefPrep? sym pt.stripRef).bind fun upt =>
        match upt.ty with
        | .ptr inn | .uniquePtr inn => some inn
        | _ => none
  | .unary .addrOf sub =>
    (inferSimpleExprTyInScope? sym sc localTys sub).map fun st => QualType.plain (.ptr st.stripRef)
  | .optSome ty? v =>
    let el? := match ty? with
      | some t => resolveTypeInPrepScope? sym sc t
      | none => inferSimpleExprTyInScope? sym sc localTys v
    el?.map fun el => QualType.plain (.optional { el with isConst := false })
  | .optNone (some t) =>
    (resolveTypeInPrepScope? sym sc t).map fun el => QualType.plain (.optional el)
  | .expOk (some ok) (some err) _ | .expErr (some ok) (some err) _ =>
    (resolveTypeInPrepScope? sym sc ok).bind fun ok' =>
      (resolveTypeInPrepScope? sym sc err).map fun err' =>
        QualType.plain (.expected ok' err')
  | .spanMake (some t) _ _ =>
    (resolveTypeInPrepScope? sym sc t).map fun el => QualType.plain (.span el)
  | .call fn isG _ =>
    if fn.length == 1 && fn.head!.startsWith fnRefCtorSentinelPfx then
      let cls := (fn.head!.drop fnRefCtorSentinelPfx.length).toString
      some (QualType.plain (.structTag [cls] false))
    else if fn.length == 1 && fn.head!.startsWith fnRefCallSentinelPfx then
      let cls := (fn.head!.drop fnRefCallSentinelPfx.length).toString
      (lookupFnRefSig? sym (QualType.plain (.structTag [cls] false))).map (·.2.1)
    else
      let localHit? : Option (Option QualType) :=
        if !isG && fn.length == 1 then
          let nm := fn.head!
          match localTys.get? nm with
          | some lty => some (callableRetTyCanonical? sym lty)
          | none =>
            match sc.enclosingCls? with
            | some encCls =>
              match lookupMethodsInHierarchyPrep sym encCls nm with
              | some (_, _, mis) => some (uniqueRetTy? (mis.map (·.retTy)))
              | none => none
            | none => none
        else none
      match localHit? with
      | some res => res
      | none =>
        match resolveFnStemInScope sym sc.curNs sc.curUsings fn isG with
        | .error _ => none
        | .ok (some stem) =>
          let ovs := sym.fnOverloads.getD stem []
          let cands :=
            if !ovs.isEmpty then ovs
            else match sym.fnByMangled.get? stem with | some fi => [fi] | none => []
          uniqueRetTy? (cands.map (·.retTy))
        | .ok none =>
          match resolveTypeInPrepScope? sym sc (QualType.plain (.named fn isG)) with
          | some rty => some { rty with isConst := false }
          | none =>
            if fn.length >= 2 then
              match resolveClassInScope sym sc.curNs sc.curUsings fn.dropLast isG with
              | .ok (some clsCanon) =>
                (lookupMethodsInHierarchyPrep sym clsCanon fn.getLast!).bind fun (_, _, mis) =>
                  uniqueRetTy? (mis.map (·.retTy))
              | _ => none
            else if !isG && fn.length == 1 then
              c0BuiltinRetTy? fn.head!
            else none
  | .methodCall o meth _ | .arrowMethodCall o meth _ =>
    let isArr := e matches .arrowMethodCall _ _ _
    (inferSimpleExprTyInScope? sym sc localTys o).bind fun ot =>
      let recv? := if isArr then
          (unwrapCanonicalTypedefPrep? sym ot.stripRef).bind fun upt =>
            match upt.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
        else some ot.stripRef
      recv?.bind fun rt =>
        match lookupClassOfCanonicalQual? sym rt with
        | some ci =>
          match lookupMethodsInHierarchyPrep sym ci.canonName meth with
          | some (_, _, mis) => uniqueRetTy? (mis.map (·.retTy))
          | none =>
            (lookupFieldTyInClass? sym ci meth).bind (callableRetTyCanonical? sym)
        | none =>
          (unwrapCanonicalTypedefPrep? sym rt).bind fun urt =>
            match urt.ty with
            | .optional elem =>
              if meth == "value" || meth == "value_or" || meth == "value_unchecked" then some elem
              else if meth == "has_value" || meth == "empty" then some (QualType.plain .bool)
              else none
            | .expected ok err =>
              if meth == "value" || meth == "value_or" || meth == "value_unchecked" then some ok
              else if meth == "error" || meth == "error_unchecked" then some err
              else if meth == "has_value" || meth == "is_ok" || meth == "is_err" then
                some (QualType.plain .bool)
              else none
            | .span el | .boringArray el | .inplaceVector el _ =>
              if meth == "at" || meth == "front" || meth == "back" then some el
              else if meth == "data" then some (QualType.plain (.ptr el))
              else if meth == "size" || meth == "capacity" then some (QualType.plain CppType.u64)
              else if meth == "empty" || meth == "full" then some (QualType.plain .bool)
              else none
            | _ => none
  | _ => none

public def deduceSimpleAutoTyInScope? (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (declTy : QualType) (initE : CppExpr) :
    Option QualType :=
  (inferSimpleExprTyInScope? sym sc localTys initE).map fun ti =>
    let iv := ti.stripRef
    match declTy.ty with
    | .auto => { ty := iv.ty, isConst := declTy.isConst }
    | .ref inner =>
      if inner.ty == .auto then
        QualType.plain (.ref { ty := iv.ty, isConst := inner.isConst || iv.isConst })
      else declTy
    | .ptr inner =>
      if inner.ty == .auto then
        match iv.ty with
        | .ptr pEl | .array pEl _ =>
          { ty := .ptr { pEl with isConst := inner.isConst || pEl.isConst },
            isConst := declTy.isConst }
        | _ => declTy
      else declTy
    | _ => declTy

/-- Update block-scoped `localTys` for a structured-binding declaration in `sc`. -/
public def bindStructBindLocalTysInScope (sym : SymbolTable) (sc : PrepScope)
    (localTys : Std.HashMap String QualType) (vars : List StructBindVar) (initE : CppExpr) :
    Std.HashMap String QualType :=
  let elemTys? : Option (List QualType) :=
    (inferSimpleExprTyInScope? sym sc localTys initE).bind fun dt =>
      match dt.stripRef.ty with
      | .tuple ts => some ts
      | _ => (lookupClassOfCanonicalQual? sym dt).map fun ci =>
          (ci.fields.filter fun f => f.name != "__base").map (·.ty)
  (List.range vars.length).foldl (fun acc i =>
    let v := vars[i]!
    if v.isDiscard then acc
    else match elemTys?.bind (·[i]?) with
      | some et => acc.insert v.name et
      | none => acc.erase v.name) localTys

public partial def inferSimpleExprTy? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (e : CppExpr) : Option QualType :=
  match e with
  | .intLit v suf isDec => some (QualType.plain (cppTypeOfC0Int (intLitType v suf isDec)))
  | .floatLit _ => some (QualType.plain .f64)
  | .boolLit _ => some (QualType.plain .bool)
  | .nullptr => some (QualType.plain .nullptrTy)
  | .var nm => localTys.get? nm
  | .cast ty _ | .staticCast ty _ | .reinterpretCast ty _ => some ty
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ =>
    some (QualType.plain CppType.u64)
  | .stdMove sub => (inferSimpleExprTy? sym localTys sub).map (·.stripRef)
  | .ctorCall ty _ => some { ty with isConst := false }
  | .field b fld =>
    (inferSimpleExprTy? sym localTys b).bind fun bt =>
      (lookupClassOfQualPrep? sym bt).bind fun ci =>
        lookupFieldTyInClass? sym ci fld
  | .arrow p fld =>
    (inferSimpleExprTy? sym localTys p).bind fun pt =>
      (unwrapCastTypedefPrep sym pt.stripRef).bind fun upt =>
        match upt.ty with
        | .ptr inn | .uniquePtr inn =>
          (unwrapCastTypedefPrep sym inn).bind fun uinn =>
            (lookupClassOfQualPrep? sym uinn).bind fun ci =>
              lookupFieldTyInClass? sym ci fld
        | _ => none
  | .index a _ =>
    (inferSimpleExprTy? sym localTys a).bind fun aty =>
      (unwrapCastTypedefPrep sym aty.stripRef).bind fun uaty =>
        match uaty.ty with
        | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
        | _ => none
  | .unary .deref p =>
    (inferSimpleExprTy? sym localTys p).bind fun pt =>
      (unwrapCastTypedefPrep sym pt.stripRef).bind fun upt =>
        match upt.ty with
        | .ptr inn | .uniquePtr inn => some inn
        | _ => none
  | .unary .addrOf sub =>
    (inferSimpleExprTy? sym localTys sub).map fun st => QualType.plain (.ptr st.stripRef)
  | .call fn _ _ =>
    let stem := manglePath fn
    if fn.length == 1 && fn.head!.startsWith fnRefCtorSentinelPfx then
      let cls := (fn.head!.drop fnRefCtorSentinelPfx.length).toString
      some (QualType.plain (.structTag [cls] false))
    else if fn.length == 1 && fn.head!.startsWith fnRefCallSentinelPfx then
      let cls := (fn.head!.drop fnRefCallSentinelPfx.length).toString
      (lookupFnRefSig? sym (QualType.plain (.structTag [cls] false))).map (·.2.1)
    else match sym.fnByMangled.get? stem with
      | some fi => some fi.retTy
      | none =>
        match sym.fnOverloads.getD stem [] with
        | [fi] => some fi.retTy
        | _ =>
          match fn.getLast? with
          | some raw =>
            match sym.fnOverloads.getD raw [] with
            | [fi] => some fi.retTy
            | _ => c0BuiltinRetTy? raw
          | none => none
  | .methodCall o meth _ | .arrowMethodCall o meth _ =>
    let isArr := e matches .arrowMethodCall _ _ _
    (inferSimpleExprTy? sym localTys o).bind fun ot =>
      let recv? := if isArr then
          match ot.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
        else some ot.stripRef
      recv?.bind fun rt =>
        (lookupClassOfQualPrep? sym rt).bind fun ci =>
          match lookupMethodsInHierarchyPrep sym ci.canonName meth with
          | some (_, _, [mi]) => some mi.retTy
          | _ => none
  | _ => none

def deduceSimpleAutoTy? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (declTy : QualType) (initE : CppExpr) : Option QualType :=
  (inferSimpleExprTy? sym localTys initE).map fun ti =>
    let iv := ti.stripRef
    match declTy.ty with
    | .auto => { ty := iv.ty, isConst := declTy.isConst }
    | .ref inner =>
      if inner.ty == .auto then
        QualType.plain (.ref { ty := iv.ty, isConst := inner.isConst || iv.isConst })
      else declTy
    | .ptr inner =>
      if inner.ty == .auto then
        match iv.ty with
        | .ptr pEl | .array pEl _ =>
          { ty := .ptr { pEl with isConst := inner.isConst || pEl.isConst },
            isConst := declTy.isConst }
        | _ => declTy
      else declTy
    | _ => declTy

/-- Update block-scoped `localTys` for a structured-binding declaration. -/
def bindStructBindLocalTys (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (vars : List StructBindVar) (initE : CppExpr) : Std.HashMap String QualType :=
  let elemTys? : Option (List QualType) :=
    (inferSimpleExprTy? sym localTys initE).bind fun dt =>
      match dt.stripRef.ty with
      | .tuple ts => some ts
      | _ => (lookupClassOfQualPrep? sym dt).map fun ci =>
          (ci.fields.filter fun f => f.name != "__base").map (·.ty)
  (List.range vars.length).foldl (fun acc i =>
    let v := vars[i]!
    if v.isDiscard then acc
    else match elemTys?.bind (·[i]?) with
      | some et => acc.insert v.name et
      | none => acc.erase v.name) localTys

end LeanQbe.T.Frontend.C0.Cpp
