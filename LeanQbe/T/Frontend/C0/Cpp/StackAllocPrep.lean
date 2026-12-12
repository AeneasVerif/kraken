/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
import LeanQbe.T.Frontend.C0.Cpp.AstMap
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Stack-Allocation Preparation & Escape Analysis (`Cpp.StackAllocPrep`)

Pure (non-`meta`) helper analyses supporting SA-4 addressable stack objects and `CPP-LAM-3`
`[&local]` / `cpp0::function_ref` stack-slot promotion:
* Shared `cpp0::function_ref` sentinel, hierarchy lookup, and alias-scan helpers.
* `collectAddrTakenInStmts`: collects every local identifier whose address is taken via `&x`,
  `&x.f...`, or that is bound to a memory-backed reference / passed as a `T &` / memory-backed
  `const T &` / `cpp0::function_ref` argument (skipping unevaluated `sizeof(...)` operands).
* `checkNoStackPointerEscape`: scope-depth-aware forward taint analysis with control-flow joining
  and loop fixpoint propagation, rejecting returning or storing stack-derived pointers, references,
  `function_ref`s, or wrapper aggregates beyond the lifetime of their referent stack slot.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 0. Shared `cpp0::function_ref`, Hierarchy & Alias-Scan Helpers -/

def fnRefClsPrefix : String := "__cpp0_fnref_"
def fnRefSigMethName : String := "__fnref_sig"
def fnRefCtorSentinelPfx : String := "__cpp0_fnref_ctor__:"
def fnRefCallSentinelPfx : String := "__cpp0_fnref_call__:"
def fnRefBindNullPfx : String := "__cpp0_fnref_bind_null__:"
def fnRefBindStaticPfx : String := "__cpp0_fnref_bind_static__:"
def fnRefBindObjPfx : String := "__cpp0_fnref_bind_obj__:"
def fnRefBindTempPfx : String := "__cpp0_fnref_bind_temp__:"

def mkFnRefCtorSentinel (cls : String) : String := s!"{fnRefCtorSentinelPfx}{cls}"
def mkFnRefCallSentinel (cls : String) : String := s!"{fnRefCallSentinelPfx}{cls}"
def mkFnRefBindNullSentinel (cls : String) : String := s!"{fnRefBindNullPfx}{cls}"
def mkFnRefBindStaticSentinel (cls tgt : String) : String := s!"{fnRefBindStaticPfx}{cls}:{tgt}"
def mkFnRefBindObjSentinel (cls callableCls opCallMangled : String) (isConst : Bool) : String :=
  s!"{fnRefBindObjPfx}{cls}:{callableCls}:{opCallMangled}:{if isConst then "1" else "0"}"
def mkFnRefBindTempSentinel (cls callableCls opCallMangled : String) : String :=
  s!"{fnRefBindTempPfx}{cls}:{callableCls}:{opCallMangled}"

/-- Recognize whether `qt` names a synthesized `__cpp0_fnref_*` handle struct. -/
def isFnRefStructQual (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .structTag [cls] _ | .named [cls] _ => cls.startsWith fnRefClsPrefix
  | _ => false

/-- Recognize a synthesized `struct __cpp0_fnref_<sigKey>` type in `sym`, returning
`(clsName, retTy, paramTys)` from its marker `__fnref_sig` method. -/
def lookupFnRefSig? (sym : SymbolTable) (qt : QualType) :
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
def lookupMethodsInHierarchyPrep (sym : SymbolTable) (clsCanon meth : String) :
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
def selectFnRefOpCall (sym : SymbolTable) (enclosingCls? : Option String) (callableCls : String)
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
def paramDeclsMatchPrep (a b : List ParamDecl) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) =>
    { pa.ty with isConst := false } == { pb.ty with isConst := false }

private partial def collectLocalNamesStmt (acc : Std.HashSet String)
    (s : CppStmt) : Std.HashSet String :=
  let acc1 := match s with
    | .decl _ nm _ | .autoDecl _ nm _ | .ctorDecl _ nm _
    | .tryStmt _ nm _ | .rangeFor _ nm _ _ => acc.insert nm
    | .structBindDecl _ _ vars _ =>
      vars.foldl (fun a v => if v.isDiscard then a else a.insert v.name) acc
    | .callStmt tgts _ _ _ =>
      tgts.foldl (fun a t => match t with | .decl _ nm => a.insert nm | _ => a) acc
    | _ => acc
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) collectLocalNamesStmt acc1 s

/-- Collect all parameter and local variable names declared anywhere in `body`. -/
def collectBodyLocalNames (params : List ParamDecl) (body : List CppStmt) : Std.HashSet String :=
  let pSet := params.foldl (fun a p => match p.name with | some nm => a.insert nm | none => a) {}
  body.foldl collectLocalNamesStmt pSet

/-- Collect all field names visible on `clsCanon` and its ancestors. -/
def classFieldNamesInHierarchy (sym : SymbolTable) (clsCanon : String) : Std.HashSet String :=
  match sym.classes.get? clsCanon with
  | none => {}
  | some ci =>
    (clsCanon :: ci.ancestors).foldl (fun acc anc =>
      match sym.classes.get? anc with
      | some aci =>
        aci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name) acc
      | none => acc) {}

/-- Collect all data-member names across every class in `sym`. -/
def allClassFieldNames (sym : SymbolTable) : Std.HashSet String :=
  sym.classes.toList.foldl (fun acc (_, ci) =>
    ci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name) acc) {}

private def isMutablePtrCastTarget (tgt : QualType) : Bool :=
  match tgt.ty with
  | .ptr inner => !inner.isConst
  | _ => false

/-- True iff `e` contains a `reinterpret_cast` or C-style cast to a non-const pointer type. -/
partial def exprHasMutablePtrCast : CppExpr → Bool
  | .reinterpretCast tgt sub | .cast tgt sub =>
    isMutablePtrCastTarget tgt || exprHasMutablePtrCast sub
  | e => AstMap.anyExprChildren exprHasMutablePtrCast e

private def lvalHasMutablePtrCast (lv : CppLVal) : Bool :=
  AstMap.anyLValExprs exprHasMutablePtrCast lv

/-- True iff `s` contains any cast to a non-const pointer type. -/
partial def stmtHasMutablePtrCast (s : CppStmt) : Bool :=
  AstMap.anyStmtChildren exprHasMutablePtrCast lvalHasMutablePtrCast stmtHasMutablePtrCast s

private def clsTagOfQualPrep? (qt : QualType) : Option String :=
  match qt.stripRef.ty with
  | .structTag p _ | .unionTag p _ | .named p _ => p.getLast?
  | _ => none

private def unaryOpTag? : UnaryOp → Option String
  | .neg => some "op_neg"
  | .bitnot => some "op_bitnot"
  | .lognot => some "op_lognot"
  | .deref => some "op_deref"
  | _ => none

private def binOpTag? : BinOp → Option String
  | .add => some "op_add" | .sub => some "op_sub" | .mul => some "op_mul"
  | .div => some "op_div" | .mod => some "op_mod"
  | .bitand => some "op_bitand" | .bitor => some "op_bitor" | .bitxor => some "op_bitxor"
  | .shl => some "op_shl" | .shr => some "op_shr"
  | .eq => some "op_eq" | .ne => some "op_ne" | .lt => some "op_lt"
  | .le => some "op_le" | .gt => some "op_gt" | .ge => some "op_ge"
  | .logand | .logor => none

/-- Collect direct, operator (`#op:*`), and indirect/callable (`#indirect`) call stems in `e`. -/
partial def collectDirectCallStemsExpr (locNms allFlds : Std.HashSet String)
    (e : CppExpr) : List String :=
  let own : List String := match e with
    | .unary op _ =>
      match unaryOpTag? op with | some t => [s!"#op:{t}"] | none => []
    | .binary op _ _ =>
      match binOpTag? op with | some t => [s!"#op:{t}"] | none => []
    | .index _ _ => ["#op:op_index"]
    | .callExpr _ _ => ["#op:op_call", "#indirect"]
    | .call fn _ _ =>
      let rawTok := match fn.getLast? with | some r => [s!"#raw:{r}"] | none => []
      let indTok := match fn with
        | [nm] => if locNms.contains nm then ["#op:op_call", "#indirect"] else []
        | _ => []
      [manglePath fn] ++ rawTok ++ indTok
    | .methodCall _ m _ | .arrowMethodCall _ m _ =>
      let indTok := if allFlds.contains m then ["#op:op_call", "#indirect"] else []
      [m, s!"#meth:{m}"] ++ indTok
    | .ctorCall ty _ =>
      match clsTagOfQualPrep? ty with | some c => [s!"#ctor:{c}", s!"#dtor:{c}"] | none => []
    | _ => []
  AstMap.foldExprChildren
    (fun acc sub => acc ++ collectDirectCallStemsExpr locNms allFlds sub) own e

private partial def collectDirectCallStemsLVal (locNms allFlds : Std.HashSet String) :
    CppLVal → List String
  | .index a i =>
    ["#op:op_index"] ++ collectDirectCallStemsExpr locNms allFlds a ++
      collectDirectCallStemsExpr locNms allFlds i
  | .deref p | .arrow p _ => ["#op:op_deref"] ++ collectDirectCallStemsExpr locNms allFlds p
  | .dot b _ => collectDirectCallStemsLVal locNms allFlds b
  | lv => AstMap.foldLValExprs
      (fun acc e => acc ++ collectDirectCallStemsExpr locNms allFlds e) [] lv

/-- Collect direct, operator (`#op:*`), and indirect/callable (`#indirect`) call stems in `s`. -/
partial def collectDirectCallStemsStmt (locNms allFlds : Std.HashSet String)
    (s : CppStmt) : List String :=
  let own : List String := match s with
    | .decl ty _ (.expr _) =>
      match clsTagOfQualPrep? ty with | some c => [s!"#dtor:{c}"] | none => []
    | .decl ty _ .zeroInit | .decl ty _ (.ctorArgs _) | .ctorDecl ty _ _ =>
      match clsTagOfQualPrep? ty with | some c => [s!"#ctor:{c}", s!"#dtor:{c}"] | none => []
    | .assign _ _ _ => ["#op:op_assign"]
    | .callStmt _ fn _ _ =>
      let rawTok := match fn.getLast? with | some r => [s!"#raw:{r}"] | none => []
      let indTok := match fn with
        | [nm] => if locNms.contains nm then ["#op:op_call", "#indirect"] else []
        | _ => []
      [manglePath fn] ++ rawTok ++ indTok
    | _ => []
  AstMap.foldStmtChildren
    (fun acc e => acc ++ collectDirectCallStemsExpr locNms allFlds e)
    (fun acc lv => acc ++ collectDirectCallStemsLVal locNms allFlds lv)
    (fun acc st => acc ++ collectDirectCallStemsStmt locNms allFlds st) own s

private partial def exprHasBareThisEscape : CppExpr → Bool
  | .thisExpr => true
  | .arrow .thisExpr _ => false
  | .arrowMethodCall .thisExpr _ as => as.any exprHasBareThisEscape
  | e => AstMap.anyExprChildren exprHasBareThisEscape e

/-- True iff `s` lets bare `this` escape (beyond direct `this->field` / `this->meth(...)`). -/
partial def stmtHasBareThisEscape (s : CppStmt) : Bool :=
  AstMap.anyStmtChildren exprHasBareThisEscape (fun _ => false) stmtHasBareThisEscape s

/-! ## 1. Address-Taken & Reference-Bound Local Scanner -/

/-- Return the root local variable name if `e` is `nm` or a field chain `nm.f1.f2`. -/
partial def rootVarOfFieldChain? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => rootVarOfFieldChain? b
  | _ => none

private partial def exprTakesAddrIn (acc : Std.HashSet String)
    (e : CppExpr) : Std.HashSet String :=
  match e with
  | .sizeofExpr _ => acc
  | _ =>
    let acc1 := match e with
      | .unary .addrOf sub =>
        match rootVarOfFieldChain? sub with
        | some nm => acc.insert nm
        | none => acc
      | _ => acc
    AstMap.foldExprChildren exprTakesAddrIn acc1 e

private def lvalTakesAddrIn (acc : Std.HashSet String)
    (lv : CppLVal) : Std.HashSet String :=
  AstMap.foldLValExprs exprTakesAddrIn acc lv

private def classIsValueReg (ci : ClassInfo) : Bool :=
  !ci.isUnion && !ci.isPolymorphic && (ci.kind matches .regHandle _)

private def constRefNeedsMemBacking (sym : SymbolTable) : Nat → QualType → Bool
  | 0, _ => true
  | fuel + 1, inner =>
    if !inner.isConst then true
    else
      match inner.ty with
      | .bool | .int _ _ | .f64 | .ptr _ | .enumTag _ _ => false
      | .structTag p _ | .named p _ =>
        let key := manglePath p
        match sym.classes.get? key with
        | some ci => !classIsValueReg ci
        | none =>
          match sym.typedefs.get? key with
          | some target => constRefNeedsMemBacking sym fuel { target with isConst := true }
          | none =>
            if sym.enums.contains key then false
            else
              match p.getLast? with
              | some raw =>
                let matching := sym.classes.toList.filterMap fun (_, ci) =>
                  if ci.rawName == raw then some ci else none
                if !matching.isEmpty && matching.all classIsValueReg then false
                else if sym.enums.toList.any (fun (_, ei) =>
                    ei.canonName == raw || ei.canonName.endsWith s!"__{raw}") then false
                else true
              | none => true
      | _ => true

private def lookupClassInfoByPath? (sym : SymbolTable) (p : List String) : Option ClassInfo :=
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

private def lookupClassOfQualPrep? (sym : SymbolTable) (qt : QualType) : Option ClassInfo :=
  match qt.stripRef.ty with
  | .structTag p _ | .unionTag p _ | .named p _ => lookupClassInfoByPath? sym p
  | _ => none

private def lookupFieldTyInClass? (sym : SymbolTable) (ci : ClassInfo) (fld : String) :
    Option QualType :=
  (ci.canonName :: ci.ancestors).findSome? fun anc =>
    (sym.classes.get? anc).bind fun aci =>
      (aci.fields.find? fun f => f.name == fld && f.name != "__base").map (·.ty)

private partial def inferSimpleExprTy? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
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
      match pt.stripRef.ty with
      | .ptr inn | .uniquePtr inn =>
        (lookupClassOfQualPrep? sym inn).bind fun ci =>
          lookupFieldTyInClass? sym ci fld
      | _ => none
  | .index a _ =>
    (inferSimpleExprTy? sym localTys a).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .unary .deref p =>
    (inferSimpleExprTy? sym localTys p).bind fun pt =>
      match pt.stripRef.ty with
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

private partial def inferSimpleLValTy? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (lv : CppLVal) : Option QualType :=
  match lv with
  | .var nm => localTys.get? nm
  | .dot b fld =>
    (inferSimpleLValTy? sym localTys b).bind fun bt =>
      (lookupClassOfQualPrep? sym bt).bind fun ci => lookupFieldTyInClass? sym ci fld
  | .arrow p fld =>
    (inferSimpleExprTy? sym localTys p).bind fun pt =>
      match pt.stripRef.ty with
      | .ptr inn | .uniquePtr inn =>
        (lookupClassOfQualPrep? sym inn).bind fun ci => lookupFieldTyInClass? sym ci fld
      | _ => none
  | .deref p =>
    (inferSimpleExprTy? sym localTys p).bind fun pt =>
      match pt.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
  | .index a _ =>
    (inferSimpleExprTy? sym localTys a).bind fun aty =>
      match aty.stripRef.ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .exprDot b fld =>
    (inferSimpleExprTy? sym localTys b).bind fun bt =>
      (lookupClassOfQualPrep? sym bt).bind fun ci => lookupFieldTyInClass? sym ci fld

private def deduceSimpleAutoTy? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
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

private partial def collectLocalDeclTysStmt (sym : SymbolTable)
    (acc : Std.HashMap String QualType) (s : CppStmt) : Std.HashMap String QualType :=
  let acc1 := match s with
    | .decl ty nm _ | .ctorDecl ty nm _ => acc.insert nm ty
    | .autoDecl declTy nm initE =>
      match deduceSimpleAutoTy? sym acc declTy initE with
      | some dt => acc.insert nm dt
      | none => acc
    | .callStmt tgts _ _ _ =>
      tgts.foldl (fun a t => match t with | .decl dty nm => a.insert nm dty | _ => a) acc
    | .rangeFor ty nm _ _ => if !ty.hasAuto then acc.insert nm ty else acc
    | _ => acc
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) (collectLocalDeclTysStmt sym) acc1 s

private def refDeclNeedsMemBacking (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (inner : QualType) (initE : CppExpr) : Bool :=
  if !inner.isConst then true
  else if inner.ty == .auto then
    match inferSimpleExprTy? sym localTys initE with
    | some vty => constRefNeedsMemBacking sym 8 { vty with isConst := true }
    | none => true
  else constRefNeedsMemBacking sym 8 inner

private partial def stmtTakesAddrIn (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (state : Std.HashSet String × List (String × String))
    (s : CppStmt) : Std.HashSet String × List (String × String) :=
  let (acc0, edges0) := state
  let (acc1, edges1) := match s with
    | .decl ty refNm (.expr initE) | .autoDecl ty refNm initE =>
      match ty.ty with
      | .ref inner =>
        match rootVarOfFieldChain? initE with
        | some nm =>
          if refDeclNeedsMemBacking sym localTys inner initE then (acc0.insert nm, edges0)
          else (acc0, (refNm, nm) :: edges0)
        | none => (acc0, edges0)
      | _ => (acc0, edges0)
    | _ => (acc0, edges0)
  AstMap.foldStmtChildren
    (fun (a, es) e => (exprTakesAddrIn a e, es))
    (fun (a, es) lv => (lvalTakesAddrIn a lv, es))
    (stmtTakesAddrIn sym localTys)
    (acc1, edges1) s

private def propagateValRefEdges (edges : List (String × String))
    (acc0 : Std.HashSet String) : Std.HashSet String :=
  if edges.isEmpty then acc0
  else
    let rec go : Nat → Std.HashSet String → Std.HashSet String
      | 0, acc => acc
      | fuel + 1, acc =>
        let (acc', changed) := edges.foldl (fun (s, ch) (refNm, rootNm) =>
          if s.contains refNm && !s.contains rootNm then (s.insert rootNm, true)
          else (s, ch)) (acc, false)
        if changed then go fuel acc' else acc'
    go edges.length acc0

/-- True iff a non-reference local variable of type `qt` can be stackalloc-promoted when its
address is taken (`&x`) or bound to a memory-backed reference (`T &` / aliased `const T &`). -/
def isPromotableLocalQualTy (sym : SymbolTable) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .bool | .int _ _ | .f64 | .ptr _ | .fnPtr _ _ | .enumTag _ _ => true
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    sym.classes.contains nm || sym.enums.contains nm
  | _ => false

private def isByteOrVoidTy : CppType → Bool
  | .void | .int false 8 | .int true 8 => true
  | _ => false

private def mutWriteTyMayAliasCls (ci : ClassInfo) (wTy : CppType) : Bool :=
  isByteOrVoidTy wTy ||
  (match wTy with
   | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ => nm == ci.canonName
   | _ => false) ||
  ci.fields.any fun f => f.ty.ty == wTy || isByteOrVoidTy f.ty.ty

private def paramHasMutWriterForCls (ci : ClassInfo) (qt : QualType) : Bool :=
  match qt.ty with
  | .ptr inn | .ref inn | .rvalRef inn | .span inn | .uniquePtr inn =>
    !inn.isConst && mutWriteTyMayAliasCls ci inn.ty
  | _ => false

private def scalarMayAliasWriteTy (sym : SymbolTable) (readTy writeTy : CppType) : Bool :=
  let norm (t : CppType) : CppType := match t with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with | some ei => ei.baseTy.ty | none => t
    | _ => t
  let r := norm readTy
  let w := norm writeTy
  if isByteOrVoidTy r || isByteOrVoidTy w then true
  else if r == w then true
  else match r, w with
    | .int _ w1, .int _ w2 => w1 == w2
    | .ptr _, .ptr _ => true
    | _, _ => false

private partial def qualHasMutWriterForScalar (sym : SymbolTable) (readTy : CppType)
    (qt : QualType) (fuel : Nat := 8) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
  | .ptr inn | .ref inn | .rvalRef inn | .span inn | .uniquePtr inn =>
    (!inn.isConst && scalarMayAliasWriteTy sym readTy inn.ty) ||
      qualHasMutWriterForScalar sym readTy inn (fuel - 1)
  | .boringArray inn =>
    let eff := { inn with isConst := qt.isConst || inn.isConst }
    (!eff.isConst && scalarMayAliasWriteTy sym readTy inn.ty) ||
      qualHasMutWriterForScalar sym readTy eff (fuel - 1)
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => ci.fields.any fun f =>
      qualHasMutWriterForScalar sym readTy { f.ty with isConst := qt.isConst || f.ty.isConst }
        (fuel - 1)
    | none => false
  | _ => false

private def constRefMayBePromotedBySiblings (sym : SymbolTable) (retTy : QualType)
    (params : List ParamDecl) (idx : Nat) (inner : QualType) : Bool :=
  match lookupClassOfQualPrep? sym inner with
  | some ci =>
    (retTy.isRef && mutWriteTyMayAliasCls ci retTy.stripRef.ty) ||
    ((List.range params.length).zip params).any fun (j, pj) =>
      j != idx && paramHasMutWriterForCls ci pj.ty
  | none =>
    (retTy.isRef && scalarMayAliasWriteTy sym inner.ty retTy.stripRef.ty) ||
    ((List.range params.length).zip params).any fun (j, pj) =>
      j != idx && qualHasMutWriterForScalar sym inner.ty pj.ty

private def markRefCallArgs (sym : SymbolTable) (includeFnRef : Bool) (hasMutReinterp : Bool)
    (retTy : QualType) (acc0 : Std.HashSet String)
    (params : List ParamDecl) (args : List CppExpr) : Std.HashSet String :=
  ((List.range params.length).zip (params.zip args)).foldl (fun acc (idx, (p, a)) =>
    let needsMemArg :=
      match p.ty.ty with
      | .ref inner =>
        !inner.isConst || hasMutReinterp || constRefNeedsMemBacking sym 8 inner ||
          constRefMayBePromotedBySiblings sym retTy params idx inner ||
          (includeFnRef && ((isFnRefType? inner).isSome || isFnRefStructQual inner))
      | _ => includeFnRef && ((isFnRefType? p.ty).isSome || isFnRefStructQual p.ty)
    if needsMemArg then
      match rootVarOfFieldChain? a with
      | some nm => acc.insert nm
      | none => acc
    else acc) acc0

private def markCallArgsForCallableTy (sym : SymbolTable) (includeFnRef : Bool)
    (acc0 : Std.HashSet String) (calleeTy : QualType) (args : List CppExpr) :
    Std.HashSet String :=
  let mkPs (pts : List QualType) : List ParamDecl := pts.map fun ty => { ty }
  if let some (_, rt, pts) := lookupFnRefSig? sym calleeTy then
    markRefCallArgs sym includeFnRef false rt acc0 (mkPs pts) args
  else if let some (rt, pts) := isFnRefType? calleeTy.stripRef then
    markRefCallArgs sym includeFnRef false rt acc0 (mkPs pts) args
  else match calleeTy.stripRef.ty with
  | .fnPtr rt pts =>
    markRefCallArgs sym includeFnRef false rt acc0 (mkPs pts) args
  | _ =>
    match lookupClassOfQualPrep? sym calleeTy with
    | some ci =>
      match lookupMethodsInHierarchyPrep sym ci.canonName "__op_call" with
      | some (_, _, mis) =>
        mis.foldl (fun a mi =>
          markRefCallArgs sym includeFnRef mi.hasMutableReinterpret mi.retTy a mi.params args) acc0
      | none => acc0
    | none => acc0

private def scanRefCallCallee (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (includeFnRef : Bool) (acc0 : Std.HashSet String) (fn : List String)
    (args : List CppExpr) : Std.HashSet String :=
  let accSent := match fn with
    | [s] =>
      if includeFnRef && (s.startsWith fnRefCtorSentinelPfx || s.startsWith fnRefBindObjPfx) then
        args.foldl (fun a arg =>
          match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
      else if s.startsWith fnRefCallSentinelPfx then
        let cls := (s.drop fnRefCallSentinelPfx.length).toString
        match lookupFnRefSig? sym (QualType.plain (.structTag [cls] false)) with
        | some (_, rt, pts) =>
          let ps := pts.map fun ty => { ty : ParamDecl }
          markRefCallArgs sym includeFnRef false rt acc0 ps args.tail
        | none => acc0
      else acc0
    | _ => acc0
  let accLoc := match fn with
    | [nm] =>
      match localTys.get? nm with
      | some lty => markCallArgsForCallableTy sym includeFnRef accSent lty args
      | none => accSent
    | _ => accSent
  let stem := manglePath fn
  let cands : List FnInfo :=
    match sym.fnByMangled.get? stem with
    | some fi => [fi]
    | none =>
      let ovs := sym.fnOverloads.getD stem []
      if !ovs.isEmpty then ovs
      else match fn.getLast? with
        | some raw =>
          let byRaw := sym.fnOverloads.getD raw []
          if !byRaw.isEmpty then byRaw
          else sym.fnByMangled.toList.filterMap fun (_, fi) =>
            if fi.rawName == raw then some fi else none
        | none => []
  cands.foldl (fun a fi =>
    markRefCallArgs sym includeFnRef fi.hasMutableReinterpret fi.retTy a fi.params args) accLoc

private partial def scanRefCallExpr (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (includeFnRef : Bool) (acc0 : Std.HashSet String) (e : CppExpr) : Std.HashSet String :=
  match e with
  | .sizeofExpr _ => acc0
  | _ =>
    let acc1 := match e with
      | .call fn _ args => scanRefCallCallee sym localTys includeFnRef acc0 fn args
      | .callExpr callee args =>
        match inferSimpleExprTy? sym localTys callee with
        | some cty => markCallArgsForCallableTy sym includeFnRef acc0 cty args
        | none => acc0
      | .methodCall obj meth args | .arrowMethodCall obj meth args =>
        let aM := sym.classes.toList.foldl (fun a (_, ci) =>
          (ci.methods.getD meth []).foldl (fun a2 mi =>
            markRefCallArgs sym includeFnRef mi.hasMutableReinterpret mi.retTy a2
              mi.params args) a) acc0
        let isArr := e matches .arrowMethodCall _ _ _
        match inferSimpleExprTy? sym localTys obj with
        | some ot =>
          let recv? := if isArr then
              match ot.stripRef.ty with | .ptr inn | .uniquePtr inn => some inn | _ => none
            else some ot.stripRef
          match recv?.bind (lookupClassOfQualPrep? sym) with
          | some ci =>
            match lookupFieldTyInClass? sym ci meth with
            | some fty => markCallArgsForCallableTy sym includeFnRef aM fty args
            | none => aM
          | none => aM
        | none => aM
      | .ctorCall ty args =>
        let accF :=
          if includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty) then
            args.foldl (fun a arg =>
              match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
          else acc0
        match ty.stripRef.ty with
        | .structTag p _ | .named p _ =>
          match lookupClassInfoByPath? sym p with
          | some ci =>
            ci.ctors.foldl (fun a ctor =>
              markRefCallArgs sym includeFnRef false (QualType.plain .void) a
                ctor.params args) accF
          | none => accF
        | _ => accF
      | _ => acc0
    AstMap.foldExprChildren (scanRefCallExpr sym localTys includeFnRef) acc1 e

private def scanRefCallLVal (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (includeFnRef : Bool) (acc0 : Std.HashSet String) (lv : CppLVal) : Std.HashSet String :=
  AstMap.foldLValExprs (scanRefCallExpr sym localTys includeFnRef) acc0 lv

private partial def scanRefCallStmt (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (includeFnRef : Bool) (acc0 : Std.HashSet String) (s : CppStmt) : Std.HashSet String :=
  let acc1 := match s with
    | .callStmt _ fn _ args => scanRefCallCallee sym localTys includeFnRef acc0 fn args
    | .ctorDecl ty _ args | .decl ty _ (.ctorArgs args) =>
      let accF :=
        if includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty) then
          args.foldl (fun a arg =>
            match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
        else acc0
      match ty.stripRef.ty with
      | .structTag p _ | .named p _ =>
        match lookupClassInfoByPath? sym p with
        | some ci =>
          ci.ctors.foldl (fun a ctor =>
            markRefCallArgs sym includeFnRef false (QualType.plain .void) a
              ctor.params args) accF
        | none => accF
      | _ => accF
    | .decl ty _ (.expr initE) =>
      let isFnRef := includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty)
      if isFnRef then
        match rootVarOfFieldChain? initE with
        | some nm => acc0.insert nm
        | none => acc0
      else acc0
    | .assign lv none rhs =>
      let accR := match rhs with
        | .call [fn] _ args =>
          if includeFnRef && fn.startsWith "__cpp0_fnref_bind" then
            args.foldl (fun a arg =>
              match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
          else acc0
        | _ => acc0
      let lvIsFnRef := includeFnRef && match inferSimpleLValTy? sym localTys lv with
        | some lty => (isFnRefType? lty).isSome || isFnRefStructQual lty
        | none => false
      if lvIsFnRef then
        match rootVarOfFieldChain? rhs with
        | some nm => accR.insert nm
        | none => accR
      else accR
    | _ => acc0
  AstMap.foldStmtChildren (scanRefCallExpr sym localTys includeFnRef)
    (scanRefCallLVal sym localTys includeFnRef) (scanRefCallStmt sym localTys includeFnRef) acc1 s

/-- Scan statement list `ss` for every variable name whose address is taken (`&x`, `&x.f`) or
that is bound directly to a memory-backed local reference or passed to a function/method/ctor
whose parameter expects a memory-backed reference (or, before Pass 3.5b, `cpp0::function_ref`).
Note: only class/struct/union locals (NOT scalars) are promoted by callers, preserving bare
`&scalar` fail-closed diagnostics! -/
def collectAddrTakenInStmts (sym : SymbolTable) (ss : List CppStmt)
    (includeFnRef : Bool := true) : Std.HashSet String :=
  let localTys := ss.foldl (collectLocalDeclTysStmt sym) {}
  let (base, valRefEdges) := ss.foldl (stmtTakesAddrIn sym localTys) ({}, [])
  let withCalls := ss.foldl (scanRefCallStmt sym localTys includeFnRef) base
  propagateValRefEdges valRefEdges withCalls

/-! ## 2. Fail-Closed Stack-Pointer & Scope-Depth Escape Checker (`checkNoStackPointerEscape`) -/

private def maxOpt (a b : Option Nat) : Option Nat :=
  match a, b with
  | some x, some y => some (Nat.max x y)
  | some x, none => some x
  | none, some y => some y
  | none, none => none

private def foldMaxOpt (xs : List (Option Nat)) : Option Nat :=
  xs.foldl maxOpt none

private partial def tyCanContainStackRef (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
    | .void | .bool | .int _ _ | .f64 | .enumTag _ _ | .nullptrTy | .fnPtr _ _ => false
    | .ptr _ | .ref _ | .rvalRef _ | .span _ => true
    | .array elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ =>
      tyCanContainStackRef sym elem (fuel - 1) seen
    | .expected ok err =>
      tyCanContainStackRef sym ok (fuel - 1) seen ||
      tyCanContainStackRef sym err (fuel - 1) seen
    | .tuple ts => ts.any fun t => tyCanContainStackRef sym t (fuel - 1) seen
    | .anonAggregate _ flds => flds.any fun f => tyCanContainStackRef sym f.ty (fuel - 1) seen
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let nm := manglePath p
      if nm.startsWith fnRefClsPrefix then true
      else if seen.contains nm then false
      else match sym.classes.get? nm with
        | some ci => ci.fields.any fun f => tyCanContainStackRef sym f.ty (fuel - 1) (nm :: seen)
        | none =>
          match sym.typedefs.get? nm with
          | some tgt => tyCanContainStackRef sym tgt (fuel - 1) (nm :: seen)
          | none => !sym.enums.contains nm
    | _ => (isFnRefType? qt).isSome

private def isInplaceVecQual (qt : QualType) : Bool :=
  match qt.stripRef.ty with
  | .inplaceVector _ _ => true
  | .structTag [nm] _ | .named [nm] _ => nm.startsWith "bssl_InplaceVector_"
  | _ => false

private structure EscapeCtx : Type where
  sym : SymbolTable
  curDepth : Nat := 1
  paramPtrs : Std.HashSet String := {}
  paramRefs : Std.HashSet String := {}
  nonLocalPtrs : Std.HashSet String := {}
  localDepth : Std.HashMap String Nat := {}
  localRefs : Std.HashSet String := {}
  refTarget : Std.HashMap String String := {}
  localArrays : Std.HashSet String := {}
  localInplaceVecs : Std.HashSet String := {}
  taintedDepth : Std.HashMap String Nat := {}
  declaredInScope : Std.HashSet String := {}
  anyDerefStackStore : Option Nat := none

private def enterEscapeScope (ctx : EscapeCtx) : EscapeCtx :=
  { ctx with curDepth := ctx.curDepth + 1, declaredInScope := {} }

private def mergeChildIntoOuter (outer child : EscapeCtx) : EscapeCtx := Id.run do
  let mut td := outer.taintedDepth
  let mut nlp := outer.nonLocalPtrs
  for (nm, _) in outer.localDepth.toList do
    if !child.declaredInScope.contains nm then
      if let some cd := child.taintedDepth.get? nm then
        let merged := maxOpt (td.get? nm) (some cd)
        if let some m := merged then
          td := td.insert nm m
      if child.nonLocalPtrs.contains nm then
        nlp := nlp.insert nm
  let anyD := maxOpt outer.anyDerefStackStore child.anyDerefStackStore
  return { outer with taintedDepth := td, nonLocalPtrs := nlp, anyDerefStackStore := anyD }

private def escapeTaintChanged (prev next : EscapeCtx) : Bool :=
  prev.anyDerefStackStore != next.anyDerefStackStore ||
  next.taintedDepth.toList.any (fun (k, v) => prev.taintedDepth.get? k != some v) ||
  next.nonLocalPtrs.toList.any (fun k => !prev.nonLocalPtrs.contains k)

private partial def rootVarOfExpr? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ | .index b _ | .cast _ b | .staticCast _ b
  | .reinterpretCast _ b | .stdMove b => rootVarOfExpr? b
  | _ => none

private def isIntPtrCastExpr : CppExpr → Bool
  | .cast _ _ | .staticCast _ _ | .reinterpretCast _ _ => true
  | _ => false

mutual
  private partial def lvalExprStackDepth (ctx : EscapeCtx) (e : CppExpr) : Option Nat :=
    match e with
    | .var nm =>
      maxOpt (ctx.localDepth.get? nm) (ctx.taintedDepth.get? nm)
    | .field b _ => lvalExprStackDepth ctx b
    | .index arr _ =>
      match arr with
      | .var nm =>
        if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
          ctx.localDepth.get? nm
        else ctx.taintedDepth.get? nm
      | .field b fld =>
        let fldIsInlineArr := ctx.sym.classes.toList.any fun (_, ci) =>
          ci.fields.any fun f => f.name == fld &&
            ((f.ty.ty matches .array _ _) || isInplaceVecQual f.ty)
        if fldIsInlineArr then maxOpt (lvalExprStackDepth ctx b) (exprStackDepth ctx arr)
        else exprStackDepth ctx arr
      | .index _ _ => maxOpt (lvalExprStackDepth ctx arr) (exprStackDepth ctx arr)
      | _ => exprStackDepth ctx arr
    | .unary .deref p | .arrow p _ => exprStackDepth ctx p
    | .cast _ sub | .staticCast _ sub | .reinterpretCast _ sub | .stdMove sub =>
      lvalExprStackDepth ctx sub
    | _ => none

  private partial def exprStackDepth (ctx : EscapeCtx) (e : CppExpr) : Option Nat :=
    match e with
    | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .thisExpr => none
    | .var nm =>
      match ctx.taintedDepth.get? nm with
      | some d => some d
      | none =>
        if ctx.localArrays.contains nm then ctx.localDepth.get? nm else none
    | .unary .addrOf sub => lvalExprStackDepth ctx sub
    | .unary .deref p =>
      if (exprStackDepth ctx p).isSome then ctx.anyDerefStackStore else none
    | .arrow p _ =>
      if (exprStackDepth ctx p).isSome then ctx.anyDerefStackStore else none
    | .field b _ => exprStackDepth ctx b
    | .index arr _ =>
      match rootVarOfExpr? arr with
      | some nm => ctx.taintedDepth.get? nm
      | none =>
        if (exprStackDepth ctx arr).isSome then ctx.anyDerefStackStore else none
    | .cast _ sub | .staticCast _ sub | .reinterpretCast _ sub | .stdMove sub =>
      exprStackDepth ctx sub
    | .binary .add l r => maxOpt (exprStackDepth ctx l) (exprStackDepth ctx r)
    | .binary .sub l r =>
      if (exprStackDepth ctx r).isSome then none else exprStackDepth ctx l
    | .ternary _ t f => maxOpt (exprStackDepth ctx t) (exprStackDepth ctx f)
    | .tupleLit es => foldMaxOpt (es.map (exprStackDepth ctx))
    | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v => exprStackDepth ctx v
    | .spanMake _ p _ => exprStackDepth ctx p
    | .stdCall fn _ args =>
      if fn == "bssl_make_span" || fn == "bssl_make_const_span" then
        foldMaxOpt (args.map fun a =>
          let isVec := match rootVarOfExpr? a with
            | some nm => ctx.localInplaceVecs.contains nm
            | none => false
          if isVec then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
          else exprStackDepth ctx a)
      else if fn == "cpp0::dyn_cast" || fn == "min" || fn == "max" || fn == "clamp" then
        foldMaxOpt (args.map (exprStackDepth ctx))
      else none
    | .ctorCall ty args =>
      if tyCanContainStackRef ctx.sym ty then foldMaxOpt (args.map (exprStackDepth ctx))
      else none
    | .methodCall obj meth args | .arrowMethodCall obj meth args =>
      let isDataMeth :=
        meth == "data" || meth == "MakeSpan" || meth == "MakeConstSpan" ||
        meth.endsWith "__data" || meth.endsWith "__data__c" ||
        meth.endsWith "__MakeSpan" || meth.endsWith "__MakeConstSpan"
      if isDataMeth then
        let isVec := match rootVarOfExpr? obj with
          | some nm => ctx.localInplaceVecs.contains nm
          | none => false
        if isVec then maxOpt (lvalExprStackDepth ctx obj) (exprStackDepth ctx obj)
        else exprStackDepth ctx obj
      else if meth == "subspan" || meth == "first" || meth == "last" || meth == "value" ||
          meth == "value_unchecked" || meth == "value_or" || meth == "error" ||
          meth == "error_unchecked" || meth == "get" || meth == "release" then
        maxOpt (exprStackDepth ctx obj) (foldMaxOpt (args.map (exprStackDepth ctx)))
      else none
    | .call [fn] _ args =>
      if fn.startsWith fnRefBindObjPfx || fn.startsWith fnRefCtorSentinelPfx then
        foldMaxOpt (args.map fun a => maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a))
      else if (fn.splitOn "__ctor").length > 1 then
        let clsNm := (fn.splitOn "__ctor").headD ""
        let canHold :=
          if clsNm.isEmpty then true
          else if clsNm.startsWith fnRefClsPrefix then true
          else match ctx.sym.classes.get? clsNm with
            | some _ => tyCanContainStackRef ctx.sym (QualType.plain (.structTag [clsNm] false))
            | none => true
        if canHold then foldMaxOpt (args.map (exprStackDepth ctx)) else none
      else match ctx.sym.fnByMangled.get? fn with
        | some fi =>
          if tyCanContainStackRef ctx.sym fi.retTy then
            foldMaxOpt ((fi.params.zip args).map fun (p, a) =>
              if p.ty.isRef then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
              else exprStackDepth ctx a)
          else none
        | none => none
    | _ => none
end

private partial def exprMayCarryNonLocalPtr (ctx : EscapeCtx) (e : CppExpr) : Bool :=
  match e with
  | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => false
  | .thisExpr => true
  | .var nm =>
    if ctx.localArrays.contains nm then false
    else ctx.nonLocalPtrs.contains nm || ctx.paramPtrs.contains nm || ctx.paramRefs.contains nm
  | .unary .addrOf sub => (lvalExprStackDepth ctx sub).isNone
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
    exprMayCarryNonLocalPtr ctx s
  | .binary .add l r => exprMayCarryNonLocalPtr ctx l || exprMayCarryNonLocalPtr ctx r
  | .binary .sub l _ => exprMayCarryNonLocalPtr ctx l
  | .ternary _ t f => exprMayCarryNonLocalPtr ctx t || exprMayCarryNonLocalPtr ctx f
  | .field b _ => exprMayCarryNonLocalPtr ctx b
  | .arrow _ _ | .unary .deref _ | .index _ _ | .call _ _ _ | .callExpr _ _
  | .methodCall _ _ _ | .arrowMethodCall _ _ _ => true
  | _ => false

private partial def exprIsPureLocalPtr (ctx : EscapeCtx) (e : CppExpr) : Bool :=
  match e with
  | .var nm =>
    ctx.localArrays.contains nm ||
      ((ctx.taintedDepth.get? nm).isSome && !ctx.nonLocalPtrs.contains nm)
  | .field b fld =>
    let fldIsInlineArr := ctx.sym.classes.toList.any fun (_, ci) =>
      ci.fields.any fun f => f.name == fld &&
        ((f.ty.ty matches .array _ _) || isInplaceVecQual f.ty)
    fldIsInlineArr && (lvalExprStackDepth ctx b).isSome
  | .unary .addrOf sub => (lvalExprStackDepth ctx sub).isSome
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
    exprIsPureLocalPtr ctx s
  | .binary .add l r =>
    (exprIsPureLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r) ||
    (exprIsPureLocalPtr ctx r && !exprMayCarryNonLocalPtr ctx l)
  | .binary .sub l _ => exprIsPureLocalPtr ctx l
  | .ternary _ t f => exprIsPureLocalPtr ctx t && exprIsPureLocalPtr ctx f
  | _ => false

private partial def lvalEscapesNonLocal (ctx : EscapeCtx) : CppLVal → Bool
  | .var nm => ctx.paramRefs.contains nm
  | .deref p | .arrow p _ | .index p _ => !exprIsPureLocalPtr ctx p
  | .dot b _ => lvalEscapesNonLocal ctx b
  | .exprDot b _ => !exprIsPureLocalPtr ctx b

private partial def lvalRootLocal? : CppLVal → Option String
  | .var nm => some nm
  | .dot b _ => lvalRootLocal? b
  | .index arr _ => rootVarOfExpr? arr
  | _ => none

private def checkAssignStackValue (ctx : EscapeCtx) (lv : CppLVal) (rhs : CppExpr) :
    Except String EscapeCtx := do
  let rhsD := exprStackDepth ctx rhs
  let rhsNonLoc := exprMayCarryNonLocalPtr ctx rhs
  if let some dSrc := rhsD then
    if lvalEscapesNonLocal ctx lv then
      throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
    match lv with
    | .var nm =>
      if ctx.localRefs.contains nm then
        let dDst := (ctx.taintedDepth.get? nm).getD 0
        if dSrc > dDst then
          throw ("cannot assign pointer/reference to inner-scope local stack storage through " ++
            s!"outer-scope reference '{nm}' (use-after-scope)")
        match ctx.refTarget.get? nm with
        | some tgt =>
          let merged := (maxOpt (ctx.taintedDepth.get? tgt) (some dSrc)).getD dSrc
          return { ctx with taintedDepth := ctx.taintedDepth.insert tgt merged }
        | none =>
          return { ctx with anyDerefStackStore := maxOpt ctx.anyDerefStackStore (some dSrc) }
      let dDst := ctx.localDepth.getD nm 0
      if dSrc > dDst then
        throw ("cannot assign pointer/reference to inner-scope local stack storage into " ++
          s!"outer-scope variable '{nm}' (use-after-scope)")
      let nextNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert nm else ctx.nonLocalPtrs.erase nm
      return { ctx with taintedDepth := ctx.taintedDepth.insert nm dSrc, nonLocalPtrs := nextNlp }
    | .dot _ _ | .index _ _ =>
      match lvalRootLocal? lv with
      | some dstNm =>
        if ctx.localRefs.contains dstNm then
          let dDst := (ctx.taintedDepth.get? dstNm).getD 0
          if dSrc > dDst then
            throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
              s!"outer-scope reference '{dstNm}' (use-after-scope)")
          match ctx.refTarget.get? dstNm with
          | some tgt =>
            let merged := (maxOpt (ctx.taintedDepth.get? tgt) (some dSrc)).getD dSrc
            let nextNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert tgt else ctx.nonLocalPtrs
            return {
              ctx with
              taintedDepth := ctx.taintedDepth.insert tgt merged
              nonLocalPtrs := nextNlp
            }
          | none =>
            return { ctx with anyDerefStackStore := maxOpt ctx.anyDerefStackStore (some dSrc) }
        let dDst := ctx.localDepth.getD dstNm 0
        if dSrc > dDst then
          throw ("cannot store pointer/reference to inner-scope local stack storage into " ++
            s!"outer-scope variable '{dstNm}' (use-after-scope)")
        let merged := (maxOpt (ctx.taintedDepth.get? dstNm) (some dSrc)).getD dSrc
        let nextNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert dstNm else ctx.nonLocalPtrs
        return {
          ctx with
          taintedDepth := ctx.taintedDepth.insert dstNm merged
          nonLocalPtrs := nextNlp
        }
      | none =>
        return { ctx with anyDerefStackStore := maxOpt ctx.anyDerefStackStore (some dSrc) }
    | .deref p | .arrow p _ | .exprDot p _ =>
      let dTgt := (exprStackDepth ctx p).getD 0
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
          "outer-scope pointer (use-after-scope)")
      return { ctx with anyDerefStackStore := maxOpt ctx.anyDerefStackStore (some dSrc) }
  else
    match lv with
    | .var nm =>
      if ctx.localRefs.contains nm then
        return ctx
      let nextNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert nm else ctx.nonLocalPtrs.erase nm
      return { ctx with taintedDepth := ctx.taintedDepth.erase nm, nonLocalPtrs := nextNlp }
    | .dot _ _ | .index _ _ =>
      match lvalRootLocal? lv with
      | some dstNm =>
        let nextNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert dstNm else ctx.nonLocalPtrs
        return { ctx with nonLocalPtrs := nextNlp }
      | none => return ctx
    | _ => return ctx

private def ctorArgsStackDepth (ctx : EscapeCtx) (ty : QualType) (args : List CppExpr) :
    Option Nat :=
  if !tyCanContainStackRef ctx.sym ty then none
  else
    foldMaxOpt (args.map fun a =>
      match a with
      | .call [fn] _ realArgs =>
        if (fn.splitOn "__ctor").length > 1 then
          foldMaxOpt (realArgs.map (exprStackDepth ctx))
        else exprStackDepth ctx a
      | _ => exprStackDepth ctx a)

private def checkRetValueEscape (ctx : EscapeCtx) (rt : QualType) (v : CppExpr) :
    Except String Unit := do
  let sd := exprStackDepth ctx v
  if rt.isRef then
    if sd.isSome || (lvalExprStackDepth ctx v).isSome then
      throw "returning reference to local stack storage would create a dangling reference"
  else if sd.isSome then
    if (lookupFnRefSig? ctx.sym rt).isSome || (isFnRefType? rt).isSome then
      throw ("cannot return cpp0::function_ref referencing local callable " ++
        "(dangling stack reference)")
    else if rt.isPtr then
      throw "cannot return pointer to local stack storage (dangling stack pointer)"
    else if tyCanContainStackRef ctx.sym rt then
      throw ("cannot return aggregate/wrapper containing pointer or reference to local " ++
        "stack storage (dangling stack pointer)")

private def checkEscapeLoop (ctx0 : EscapeCtx)
    (stepBody : EscapeCtx → Except String EscapeCtx) : Except String EscapeCtx := do
  let maxIter := ctx0.localDepth.size + 2
  let mut cur := ctx0
  for _ in [:maxIter] do
    let innerOut ← stepBody (enterEscapeScope cur)
    let merged := mergeChildIntoOuter cur innerOut
    if !escapeTaintChanged cur merged then
      return merged
    cur := merged
  pure cur

mutual
  private partial def checkEscapeStmtList (ctx0 : EscapeCtx) (retTy : QualType)
      (ss : List CppStmt) : Except String EscapeCtx := do
    let mut ctx := ctx0
    for s in ss do
      ctx ← checkEscapeStmt ctx retTy s
    pure ctx

  private partial def checkEscapeStmt (ctx : EscapeCtx) (retTy : QualType)
      (s : CppStmt) : Except String EscapeCtx := do
    match s with
    | .block ss =>
      let childOut ← checkEscapeStmtList (enterEscapeScope ctx) retTy ss
      pure (mergeChildIntoOuter ctx childOut)
    | .decl ty nm init =>
      let isArr := !ty.isRef && (ty.ty matches .array _ _)
      let isVec := !ty.isRef && isInplaceVecQual ty
      let canHold := ty.isRef || tyCanContainStackRef ctx.sym ty
      let taintD : Option Nat := match init with
        | .expr e =>
          if ty.isRef then maxOpt (lvalExprStackDepth ctx e) (exprStackDepth ctx e)
          else if canHold || isIntPtrCastExpr e then exprStackDepth ctx e
          else none
        | .ctorArgs args => ctorArgsStackDepth ctx ty args
        | .zeroInit => none
      let isNonLoc := canHold && match init with
        | .expr e => exprMayCarryNonLocalPtr ctx e
        | _ => false
      let isNonLocRef := ty.isRef && taintD.isNone
      let refTgt? : Option String :=
        if ty.isRef then
          match init with
          | .expr e =>
            (rootVarOfExpr? e).bind fun r =>
              if ctx.localDepth.contains r then some r else ctx.refTarget.get? r
          | _ => none
        else none
      let next : EscapeCtx := {
        ctx with
        paramPtrs := ctx.paramPtrs.erase nm
        paramRefs := if isNonLocRef then ctx.paramRefs.insert nm else ctx.paramRefs.erase nm
        nonLocalPtrs :=
          if isNonLoc || isNonLocRef then ctx.nonLocalPtrs.insert nm
          else ctx.nonLocalPtrs.erase nm
        localDepth :=
          if ty.isRef then ctx.localDepth.erase nm else ctx.localDepth.insert nm ctx.curDepth
        localRefs := if ty.isRef then ctx.localRefs.insert nm else ctx.localRefs.erase nm
        refTarget := match refTgt? with
          | some tgt => ctx.refTarget.insert nm tgt
          | none => ctx.refTarget.erase nm
        localArrays := if isArr then ctx.localArrays.insert nm else ctx.localArrays.erase nm
        localInplaceVecs :=
          if isVec then ctx.localInplaceVecs.insert nm else ctx.localInplaceVecs.erase nm
        taintedDepth := match taintD with
          | some d => ctx.taintedDepth.insert nm d
          | none => ctx.taintedDepth.erase nm
        declaredInScope := ctx.declaredInScope.insert nm
      }
      pure next
    | .autoDecl ty nm initE =>
      checkEscapeStmt ctx retTy (.decl ty nm (.expr initE))
    | .ctorDecl ty nm args =>
      checkEscapeStmt ctx retTy (.decl ty nm (.ctorArgs args))
    | .assign lv op? rhs =>
      if op?.isNone then checkAssignStackValue ctx lv rhs
      else pure ctx
    | .callStmt tgts fn _ args =>
      let mut cur := ctx
      if let [fnNm] := fn then
        if fnNm.endsWith "__mem" && (fnNm.splitOn "__ctor").length > 1 then
          if let thisArg :: realArgs := args then
            if let some dSrc := foldMaxOpt (realArgs.map (exprStackDepth cur)) then
              if !exprIsPureLocalPtr cur thisArg then
                throw ("cannot construct non-local object with pointer to local stack storage " ++
                  "(dangling pointer)")
              let dTgt := (exprStackDepth cur thisArg).getD 0
              if dSrc > dTgt then
                throw ("cannot store pointer to inner-scope local stack storage into " ++
                  "outer-scope object (use-after-scope)")
              match thisArg with
              | .unary .addrOf sub =>
                if let some dstNm := rootVarOfExpr? sub then
                  let merged := (maxOpt (cur.taintedDepth.get? dstNm) (some dSrc)).getD dSrc
                  cur := { cur with taintedDepth := cur.taintedDepth.insert dstNm merged }
              | _ =>
                cur := { cur with anyDerefStackStore := maxOpt cur.anyDerefStackStore (some dSrc) }
      let retTys : List QualType := match fn with
        | [fnNm] =>
          match cur.sym.fnByMangled.get? fnNm with
          | some fi =>
            match fi.retTy.ty with
            | .void => []
            | .tuple ts => ts
            | _ => [fi.retTy]
          | none => []
        | _ => []
      let argD := foldMaxOpt (args.map (exprStackDepth cur))
      for idx in [:tgts.length] do
        let t := tgts[idx]!
        let tgtCanHold := match retTys[idx]? with
          | some rt => rt.isRef || tyCanContainStackRef cur.sym rt
          | none =>
            match t with
            | .decl dty _ => dty.isRef || tyCanContainStackRef cur.sym dty
            | _ => false
        match t with
        | .decl dty nm =>
          let canHold := dty.isRef || tyCanContainStackRef cur.sym dty
          let td := if canHold && tgtCanHold then argD else none
          cur := {
            cur with
            paramPtrs := cur.paramPtrs.erase nm
            paramRefs := cur.paramRefs.erase nm
            nonLocalPtrs :=
              if canHold then cur.nonLocalPtrs.insert nm else cur.nonLocalPtrs.erase nm
            localDepth := cur.localDepth.insert nm cur.curDepth
            localRefs := cur.localRefs.erase nm
            refTarget := cur.refTarget.erase nm
            localArrays := cur.localArrays.erase nm
            localInplaceVecs := cur.localInplaceVecs.erase nm
            taintedDepth := match td with
              | some d => cur.taintedDepth.insert nm d
              | none => cur.taintedDepth.erase nm
            declaredInScope := cur.declaredInScope.insert nm
          }
        | .lval lv =>
          if tgtCanHold then
            if let some dSrc := argD then
              if lvalEscapesNonLocal cur lv then
                throw ("cannot store pointer to local stack storage into non-local output " ++
                  "(dangling pointer)")
              if let some dstNm := lvalRootLocal? lv then
                if cur.localRefs.contains dstNm then
                  let dDst := (cur.taintedDepth.get? dstNm).getD 0
                  if dSrc > dDst then
                    throw ("cannot assign pointer/reference to inner-scope local stack storage " ++
                      s!"through outer-scope reference '{dstNm}' (use-after-scope)")
                  match cur.refTarget.get? dstNm with
                  | some tgt =>
                    let merged := (maxOpt (cur.taintedDepth.get? tgt) (some dSrc)).getD dSrc
                    cur := { cur with taintedDepth := cur.taintedDepth.insert tgt merged }
                  | none =>
                    cur := {
                      cur with
                      anyDerefStackStore := maxOpt cur.anyDerefStackStore (some dSrc)
                    }
                else
                  let dDst := cur.localDepth.getD dstNm 0
                  if dSrc > dDst then
                    throw ("cannot assign pointer/reference to inner-scope local stack storage " ++
                      s!"into outer-scope variable '{dstNm}' (use-after-scope)")
                  let merged := (maxOpt (cur.taintedDepth.get? dstNm) (some dSrc)).getD dSrc
                  cur := { cur with taintedDepth := cur.taintedDepth.insert dstNm merged }
        | .discard => pure ()
      pure cur
    | .ifStmt _ t e? =>
      let tOut ← checkEscapeStmt (enterEscapeScope ctx) retTy t
      let mergedT := mergeChildIntoOuter ctx tOut
      match e? with
      | some el =>
        let eOut ← checkEscapeStmt (enterEscapeScope ctx) retTy el
        pure (mergeChildIntoOuter mergedT eOut)
      | none => pure mergedT
    | .whileStmt _ b | .doWhileStmt b _ =>
      checkEscapeLoop ctx fun inner => checkEscapeStmt inner retTy b
    | .forStmt i? _ st? b =>
      let fBase := enterEscapeScope ctx
      let fCtx ← match i? with
        | some (.block ss) => checkEscapeStmtList fBase retTy ss
        | some i => checkEscapeStmt fBase retTy i
        | none => pure fBase
      let fAfter ← checkEscapeLoop fCtx fun inner => do
        let bOut ← checkEscapeStmt inner retTy b
        match st? with
        | some st => checkEscapeStmt bOut retTy st
        | none => pure bOut
      pure (mergeChildIntoOuter ctx fAfter)
    | .switchStmt _ arms =>
      let mut acc := ctx
      for arm in arms do
        let armOut ← checkEscapeStmtList (enterEscapeScope acc) retTy arm.body
        acc := mergeChildIntoOuter acc armOut
      pure acc
    | .labelStmt _ inner => checkEscapeStmt ctx retTy inner
    | .retStmt vals =>
      match retTy.ty, vals with
      | .tuple ts, vs =>
        for (t, v) in ts.zip vs do
          checkRetValueEscape ctx t v
      | _, vs =>
        for v in vs do
          checkRetValueEscape ctx retTy v
      pure ctx
    | _ => pure ctx
end

/-- Verify that a function body does not return pointers, references, `function_ref`s, or wrapper
aggregates referencing local stack storage, store stack-derived addresses through non-local
pointers/references, or assign inner-scope stack addresses into outer-scope variables. -/
def checkNoStackPointerEscape (sym : SymbolTable) (retTy : QualType) (params : List ParamDecl)
    (body : List CppStmt) : Except String Unit := do
  let mut pPtrs : Std.HashSet String := {}
  let mut pRefs : Std.HashSet String := {}
  let mut nlPtrs : Std.HashSet String := {}
  let mut locD : Std.HashMap String Nat := {}
  for p in params do
    if let some nm := p.name then
      if p.ty.isAnyRef then
        pRefs := pRefs.insert nm
        nlPtrs := nlPtrs.insert nm
      else
        locD := locD.insert nm 1
        if p.ty.isPtr || tyCanContainStackRef sym p.ty then
          pPtrs := pPtrs.insert nm
          nlPtrs := nlPtrs.insert nm
  let ctx0 : EscapeCtx := {
    sym, curDepth := 1
    paramPtrs := pPtrs, paramRefs := pRefs, nonLocalPtrs := nlPtrs, localDepth := locD
  }
  let _ ← checkEscapeStmtList ctx0 retTy body
  pure ()

end LeanQbe.T.Frontend.C0.Cpp
