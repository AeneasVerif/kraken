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

def shortSymNamePrep (nm : String) : String :=
  (nm.splitOn "__").getLastD nm

partial def unwrapCastTypedefPrep (sym : SymbolTable) (qt : QualType)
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
partial def exprHasBareThisEscape : CppExpr → Bool
  | .thisExpr => true
  | .arrow .thisExpr _ => false
  | .arrowMethodCall .thisExpr _ as => as.any exprHasBareThisEscape
  | e => AstMap.anyExprChildren exprHasBareThisEscape e

/-- True iff `s` lets bare `this` escape (beyond direct `this->field` / `this->meth(...)`). -/
partial def stmtHasBareThisEscape (s : CppStmt) : Bool :=
  AstMap.anyStmtChildren exprHasBareThisEscape (fun _ => false) stmtHasBareThisEscape s

/-! ## 1. Address-Taken & Reference-Bound Local Scanner -/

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

def lookupClassOfQualPrep? (sym : SymbolTable) (qt : QualType) : Option ClassInfo :=
  match qt.stripRef.ty with
  | .structTag p _ | .unionTag p _ | .named p _ => lookupClassInfoByPath? sym p
  | _ => none

def lookupFieldTyInClass? (sym : SymbolTable) (ci : ClassInfo) (fld : String) :
    Option QualType :=
  (ci.canonName :: ci.ancestors).findSome? fun anc =>
    (sym.classes.get? anc).bind fun aci =>
      (aci.fields.find? fun f => f.name == fld && f.name != "__base").map (·.ty)

partial def inferSimpleExprTy? (sym : SymbolTable) (localTys : Std.HashMap String QualType)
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

private def refDeclNeedsMemBacking (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (inner : QualType) (initE : CppExpr) : Bool :=
  if !inner.isConst then true
  else if inner.ty == .auto then
    match inferSimpleExprTy? sym localTys initE with
    | some vty => constRefNeedsMemBacking sym 8 { vty with isConst := true }
    | none => true
  else constRefNeedsMemBacking sym 8 inner

private partial def exprHasMemBranch : CppExpr → Bool
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => exprHasMemBranch b
  | .ternary _ t f => exprHasMemBranch t || exprHasMemBranch f
  | _ => false

private def updateLocalTysForStmt (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (s : CppStmt) : Std.HashMap String QualType :=
  match s with
  | .decl ty nm _ | .ctorDecl ty nm _ => localTys.insert nm ty
  | .autoDecl declTy nm initE =>
    match deduceSimpleAutoTy? sym localTys declTy initE with
    | some dt => localTys.insert nm dt
    | none => localTys.erase nm
  | .structBindDecl _ _ vars initE => bindStructBindLocalTys sym localTys vars initE
  | .callStmt tgts _ _ _ =>
    tgts.foldl (fun a t => match t with | .decl dty nm => a.insert nm dty | _ => a) localTys
  | .tryStmt ty nm _ => if !ty.hasAuto then localTys.insert nm ty else localTys.erase nm
  | _ => localTys

mutual
  private partial def stmtTakesAddrScopedList (sym : SymbolTable)
      (localTys0 : Std.HashMap String QualType)
      (state0 : Std.HashSet String × List (String × String)) (ss : List CppStmt) :
      (Std.HashSet String × List (String × String)) × Std.HashMap String QualType :=
    ss.foldl (fun (st, lt) s => stmtTakesAddrScoped sym lt st s) (state0, localTys0)

  private partial def stmtTakesAddrScoped (sym : SymbolTable)
      (localTys : Std.HashMap String QualType)
      (state : Std.HashSet String × List (String × String)) (s : CppStmt) :
      (Std.HashSet String × List (String × String)) × Std.HashMap String QualType :=
    let (acc0, edges0) := state
    let (acc1, edges1) := match s with
      | .decl ty refNm (.expr initE) | .autoDecl ty refNm initE =>
        match ty.ty with
        | .ref inner =>
          let roots := rootVarsOfFieldChain initE
          let forceMemTernary := (initE matches .ternary _ _ _) && exprHasMemBranch initE
          if forceMemTernary || refDeclNeedsMemBacking sym localTys inner initE then
            (roots.foldl Std.HashSet.insert acc0, edges0)
          else
            (acc0, roots.foldl (fun es nm => (refNm, nm) :: es) edges0)
        | _ => (acc0, edges0)
      | _ => (acc0, edges0)
    match s with
    | .block ss =>
      let (st', _) := stmtTakesAddrScopedList sym localTys (acc1, edges1) ss
      (st', localTys)
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let st1 := (exprTakesAddrIn acc1 c, edges1)
      let (st2, _) := stmtTakesAddrScoped sym localTys st1 t
      let st3 := match e? with
        | some el => (stmtTakesAddrScoped sym localTys st2 el).1
        | none => st2
      (st3, localTys)
    | .whileStmt c b =>
      let st1 := (exprTakesAddrIn acc1 c, edges1)
      let (st2, _) := stmtTakesAddrScoped sym localTys st1 b
      (st2, localTys)
    | .doWhileStmt b c =>
      let (st1, _) := stmtTakesAddrScoped sym localTys (acc1, edges1) b
      ((exprTakesAddrIn st1.1 c, st1.2), localTys)
    | .forStmt i? c? st? b =>
      let (st1, forTys) := match i? with
        | some (.block ss) => stmtTakesAddrScopedList sym localTys (acc1, edges1) ss
        | some i => stmtTakesAddrScoped sym localTys (acc1, edges1) i
        | none => ((acc1, edges1), localTys)
      let st2 := match c? with | some c => (exprTakesAddrIn st1.1 c, st1.2) | none => st1
      let st3 := match st? with
        | some stepS => (stmtTakesAddrScoped sym forTys st2 stepS).1
        | none => st2
      let (st4, _) := stmtTakesAddrScoped sym forTys st3 b
      (st4, localTys)
    | .rangeFor ty nm rangeE b =>
      let st1 := (exprTakesAddrIn acc1 rangeE, edges1)
      let forTys := if !ty.hasAuto then localTys.insert nm ty else localTys.erase nm
      let (st2, _) := stmtTakesAddrScoped sym forTys st1 b
      (st2, localTys)
    | .switchStmt sc arms =>
      let st0 := (exprTakesAddrIn acc1 sc, edges1)
      let stEnd := arms.foldl (fun st arm =>
        let stV := arm.vals.foldl (fun (a, es) v => (exprTakesAddrIn a v, es)) st
        (stmtTakesAddrScopedList sym localTys stV arm.body).1) st0
      (stEnd, localTys)
    | .labelStmt _ inner =>
      stmtTakesAddrScoped sym localTys (acc1, edges1) inner
    | _ =>
      let st' := AstMap.foldStmtChildren
        (fun (a, es) e => (exprTakesAddrIn a e, es))
        (fun (a, es) lv => (lvalTakesAddrIn a lv, es))
        (fun st _ => st) (acc1, edges1) s
      (st', updateLocalTysForStmt sym localTys s)
end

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

private def constRefMayBePromotedBySiblings (sym : SymbolTable) (retTy : QualType)
    (params : List ParamDecl) (idx : Nat) (inner : QualType) : Bool :=
  (retTy.isRef && typesMayAlias sym inner.ty retTy.stripRef.ty) ||
  ((List.range params.length).zip params).any fun (j, pj) =>
    j != idx && (writableCapsOfQual sym pj.ty).any (typesMayAlias sym inner.ty)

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
          if mi.isStatic then
            markRefCallArgs sym includeFnRef mi.hasMutableReinterpret mi.retTy a mi.params args
          else
            let thisInner : QualType :=
              { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
            let thisP : ParamDecl :=
              { ty := QualType.plain (.ptr thisInner), name := some "c0_this" }
            markRefCallArgs sym includeFnRef mi.hasMutableReinterpret mi.retTy a
              (thisP :: mi.params) (.nullptr :: args)) acc0
      | none => acc0
    | none => acc0

private def markCtorRefCallArgs (sym : SymbolTable) (includeFnRef : Bool) (ci : ClassInfo)
    (forceMemThis : Bool) (acc0 : Std.HashSet String) (args : List CppExpr) :
    Std.HashSet String :=
  let useMem := ci.kind == .memOnly || forceMemThis
  let thisP : ParamDecl :=
    { ty := QualType.plain (.ptr (QualType.plain (.structTag [ci.canonName] false)))
      name := some "c0_this" }
  ci.ctors.foldl (fun a ctor =>
    let ctorMut := ctorHasMutableReinterpret sym ctor.mangledName
    let a1 := markRefCallArgs sym includeFnRef ctorMut (QualType.plain .void) a ctor.params args
    if useMem then
      markRefCallArgs sym includeFnRef ctorMut (QualType.plain .void) a1
        (thisP :: ctor.params) (.thisExpr :: args)
    else a1) acc0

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
  let accFns := cands.foldl (fun a fi =>
    markRefCallArgs sym includeFnRef fi.hasMutableReinterpret fi.retTy a fi.params args) accLoc
  match lookupClassInfoByPath? sym fn with
  | some ci => markCtorRefCallArgs sym includeFnRef ci false accFns args
  | none => accFns

private def classHasNonConstArrowOp (sym : SymbolTable) (ci : ClassInfo) : Bool :=
  (ci.canonName :: ci.ancestors).any fun anc =>
    (sym.classes.get? anc).any fun aci =>
      aci.operators.any fun (op, mi) => op == .arrow && !mi.isConst

private def markNonConstArrowRecv (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (acc : Std.HashSet String) (obj : CppExpr) : Std.HashSet String :=
  match inferSimpleExprTy? sym localTys obj with
  | some ot =>
    if ot.stripRef.isConst || (ot.stripRef.ty matches .ptr _) then acc
    else match lookupClassOfQualPrep? sym ot.stripRef with
      | some ci =>
        if classHasNonConstArrowOp sym ci then
          match rootVarOfFieldChain? obj with
          | some nm => acc.insert nm
          | none => acc
        else acc
      | none => acc
  | none => acc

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
      | .arrow obj _ => markNonConstArrowRecv sym localTys acc0 obj
      | .methodCall obj meth args | .arrowMethodCall obj meth args =>
        let isArr := e matches .arrowMethodCall _ _ _
        let accBase := if isArr then markNonConstArrowRecv sym localTys acc0 obj else acc0
        let aM := sym.classes.toList.foldl (fun a (_, ci) =>
          (ci.methods.getD meth []).foldl (fun a2 mi =>
            if mi.isStatic then
              markRefCallArgs sym includeFnRef mi.hasMutableReinterpret mi.retTy a2
                mi.params args
            else
              let thisInner : QualType :=
                { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
              let thisP : ParamDecl :=
                { ty := QualType.plain (.ptr thisInner), name := some "c0_this" }
              markRefCallArgs sym includeFnRef mi.hasMutableReinterpret mi.retTy a2
                (thisP :: mi.params) (obj :: args)) a) accBase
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
          | some ci => markCtorRefCallArgs sym includeFnRef ci false accF args
          | none => accF
        | _ => accF
      | _ => acc0
    AstMap.foldExprChildren (scanRefCallExpr sym localTys includeFnRef) acc1 e

private partial def scanRefCallLVal (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (includeFnRef : Bool) (acc0 : Std.HashSet String) (lv : CppLVal) : Std.HashSet String :=
  match lv with
  | .dot b _ => scanRefCallLVal sym localTys includeFnRef acc0 b
  | .arrow obj _ =>
    let acc1 := markNonConstArrowRecv sym localTys acc0 obj
    scanRefCallExpr sym localTys includeFnRef acc1 obj
  | _ => AstMap.foldLValExprs (scanRefCallExpr sym localTys includeFnRef) acc0 lv

mutual
  private partial def scanRefCallScopedList (sym : SymbolTable)
      (localTys0 : Std.HashMap String QualType) (includeFnRef : Bool)
      (acc0 : Std.HashSet String) (ss : List CppStmt) :
      Std.HashSet String × Std.HashMap String QualType :=
    ss.foldl (fun (acc, lt) s => scanRefCallScoped sym lt includeFnRef acc s) (acc0, localTys0)

  private partial def scanRefCallScoped (sym : SymbolTable)
      (localTys : Std.HashMap String QualType) (includeFnRef : Bool)
      (acc0 : Std.HashSet String) (s : CppStmt) :
      Std.HashSet String × Std.HashMap String QualType :=
    let acc1 := match s with
      | .callStmt _ fn _ args => scanRefCallCallee sym localTys includeFnRef acc0 fn args
      | .ctorDecl ty nm args | .decl ty nm (.ctorArgs args) =>
        let accF :=
          if includeFnRef && ((isFnRefType? ty).isSome || isFnRefStructQual ty) then
            args.foldl (fun a arg =>
              match rootVarOfFieldChain? arg with | some nm => a.insert nm | none => a) acc0
          else acc0
        match ty.stripRef.ty with
        | .structTag p _ | .named p _ =>
          match lookupClassInfoByPath? sym p with
          | some ci => markCtorRefCallArgs sym includeFnRef ci (acc0.contains nm) accF args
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
    match s with
    | .block ss =>
      let (a', _) := scanRefCallScopedList sym localTys includeFnRef acc1 ss
      (a', localTys)
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let a1 := scanRefCallExpr sym localTys includeFnRef acc1 c
      let (a2, _) := scanRefCallScoped sym localTys includeFnRef a1 t
      let a3 := match e? with
        | some el => (scanRefCallScoped sym localTys includeFnRef a2 el).1
        | none => a2
      (a3, localTys)
    | .whileStmt c b =>
      let a1 := scanRefCallExpr sym localTys includeFnRef acc1 c
      let (a2, _) := scanRefCallScoped sym localTys includeFnRef a1 b
      (a2, localTys)
    | .doWhileStmt b c =>
      let (a1, _) := scanRefCallScoped sym localTys includeFnRef acc1 b
      (scanRefCallExpr sym localTys includeFnRef a1 c, localTys)
    | .forStmt i? c? st? b =>
      let (a1, forTys) := match i? with
        | some (.block ss) => scanRefCallScopedList sym localTys includeFnRef acc1 ss
        | some i => scanRefCallScoped sym localTys includeFnRef acc1 i
        | none => (acc1, localTys)
      let a2 := match c? with
        | some c => scanRefCallExpr sym forTys includeFnRef a1 c
        | none => a1
      let a3 := match st? with
        | some stepS => (scanRefCallScoped sym forTys includeFnRef a2 stepS).1
        | none => a2
      let (a4, _) := scanRefCallScoped sym forTys includeFnRef a3 b
      (a4, localTys)
    | .rangeFor ty nm rangeE b =>
      let a1 := scanRefCallExpr sym localTys includeFnRef acc1 rangeE
      let forTys := if !ty.hasAuto then localTys.insert nm ty else localTys.erase nm
      let (a2, _) := scanRefCallScoped sym forTys includeFnRef a1 b
      (a2, localTys)
    | .switchStmt sc arms =>
      let a0 := scanRefCallExpr sym localTys includeFnRef acc1 sc
      let aEnd := arms.foldl (fun a arm =>
        let aV := arm.vals.foldl (scanRefCallExpr sym localTys includeFnRef) a
        (scanRefCallScopedList sym localTys includeFnRef aV arm.body).1) a0
      (aEnd, localTys)
    | .labelStmt _ inner =>
      scanRefCallScoped sym localTys includeFnRef acc1 inner
    | _ =>
      let a' := AstMap.foldStmtChildren (scanRefCallExpr sym localTys includeFnRef)
        (scanRefCallLVal sym localTys includeFnRef) (fun a _ => a) acc1 s
      (a', updateLocalTysForStmt sym localTys s)
end

/-- Scan statement list `ss` for every variable name whose address is taken (`&x`, `&x.f`) or
that is bound directly to a memory-backed local reference or passed to a function/method/ctor
whose parameter expects a memory-backed reference (or, before Pass 3.5b, `cpp0::function_ref`).
Note: only class/struct/union locals (NOT scalars) are promoted by callers, preserving bare
`&scalar` fail-closed diagnostics! -/
def collectAddrTakenInStmts (sym : SymbolTable) (ss : List CppStmt)
    (includeFnRef : Bool := true) : Std.HashSet String :=
  let ((base, valRefEdges), _) := stmtTakesAddrScopedList sym {} ({}, []) ss
  let (withCalls, _) := scanRefCallScopedList sym {} includeFnRef base ss
  propagateValRefEdges valRefEdges withCalls

/-! ## 2. Scope-Depth & Points-To Escape Checker (`checkNoStackPointerEscape`) -/

private structure EscapeLabelState : Type where
  taintedDepth : Std.HashMap String Nat := {}
  refAddrDepth : Std.HashMap String Nat := {}
  targetMinDepth : Std.HashMap String Nat := {}
  pointsTo : Std.HashMap String (Std.HashSet String) := {}
  pointsToUnknown : Std.HashSet String := {}
  nonLocalPtrs : Std.HashSet String := {}
  anyDerefStackStore : Option Nat := none

private structure EscapeCtx : Type where
  sym : SymbolTable
  fnEffs : FnEscapeEffects := {}
  curDepth : Nat := 1
  paramPtrs : Std.HashSet String := {}
  paramRefs : Std.HashSet String := {}
  nonLocalPtrs : Std.HashSet String := {}
  localDepth : Std.HashMap String Nat := {}
  localRefs : Std.HashSet String := {}
  localArrays : Std.HashSet String := {}
  localInplaceVecs : Std.HashSet String := {}
  localTys : Std.HashMap String QualType := {}
  taintedDepth : Std.HashMap String Nat := {}
  refAddrDepth : Std.HashMap String Nat := {}
  targetMinDepth : Std.HashMap String Nat := {}
  pointsTo : Std.HashMap String (Std.HashSet String) := {}
  pointsToUnknown : Std.HashSet String := {}
  declaredInScope : Std.HashSet String := {}
  addrTakenLocals : Std.HashSet String := {}
  anyDerefStackStore : Option Nat := none
  labelStates : Std.HashMap String EscapeLabelState := {}

private def enterEscapeScope (ctx : EscapeCtx) : EscapeCtx :=
  { ctx with curDepth := ctx.curDepth + 1, declaredInScope := {} }

private def mergeMinOpt (a : Option Nat) (b : Nat) : Nat :=
  match a with | some x => Nat.min x b | none => b

private def mergeLabelState (a b : EscapeLabelState) : EscapeLabelState := Id.run do
  let mut td := a.taintedDepth
  for (k, v) in b.taintedDepth.toList do
    td := td.insert k ((maxOpt (td.get? k) (some v)).getD v)
  let mut rad := a.refAddrDepth
  for (k, v) in b.refAddrDepth.toList do
    rad := rad.insert k ((maxOpt (rad.get? k) (some v)).getD v)
  let mut tmd := a.targetMinDepth
  for (k, v) in b.targetMinDepth.toList do
    tmd := tmd.insert k (mergeMinOpt (tmd.get? k) v)
  let mut pts := a.pointsTo
  for (k, s) in b.pointsTo.toList do
    pts := pts.insert k (unionSet (pts.getD k {}) s)
  return {
    taintedDepth := td, refAddrDepth := rad, targetMinDepth := tmd, pointsTo := pts
    pointsToUnknown := unionSet a.pointsToUnknown b.pointsToUnknown
    nonLocalPtrs := unionSet a.nonLocalPtrs b.nonLocalPtrs
    anyDerefStackStore := maxOpt a.anyDerefStackStore b.anyDerefStackStore
  }

private def captureLabelState (ctx : EscapeCtx) : EscapeLabelState := {
  taintedDepth := ctx.taintedDepth, refAddrDepth := ctx.refAddrDepth
  targetMinDepth := ctx.targetMinDepth, pointsTo := ctx.pointsTo
  pointsToUnknown := ctx.pointsToUnknown, nonLocalPtrs := ctx.nonLocalPtrs
  anyDerefStackStore := ctx.anyDerefStackStore
}

private def mergeLabelStateIntoCtx (ctx : EscapeCtx) (ls : EscapeLabelState) :
    EscapeCtx := Id.run do
  let mut td := ctx.taintedDepth
  let mut rad := ctx.refAddrDepth
  let mut tmd := ctx.targetMinDepth
  let mut pts := ctx.pointsTo
  let mut ptu := ctx.pointsToUnknown
  let mut nlp := ctx.nonLocalPtrs
  let names := ctx.localDepth.toList.map (·.1) ++ ctx.localRefs.toList
  for nm in names do
    if let some v := ls.taintedDepth.get? nm then
      td := td.insert nm ((maxOpt (td.get? nm) (some v)).getD v)
    if let some v := ls.refAddrDepth.get? nm then
      rad := rad.insert nm ((maxOpt (rad.get? nm) (some v)).getD v)
    if let some v := ls.targetMinDepth.get? nm then
      tmd := tmd.insert nm (mergeMinOpt (tmd.get? nm) v)
    if let some s := ls.pointsTo.get? nm then
      pts := pts.insert nm (unionSet (pts.getD nm {}) s)
    if ls.pointsToUnknown.contains nm then ptu := ptu.insert nm
    if ls.nonLocalPtrs.contains nm then nlp := nlp.insert nm
  return {
    ctx with
    taintedDepth := td, refAddrDepth := rad, targetMinDepth := tmd, pointsTo := pts
    pointsToUnknown := ptu, nonLocalPtrs := nlp
    anyDerefStackStore := maxOpt ctx.anyDerefStackStore ls.anyDerefStackStore
  }

private def mergeLabelMaps (a b : Std.HashMap String EscapeLabelState) :
    Std.HashMap String EscapeLabelState :=
  b.toList.foldl (fun acc (lbl, ls) =>
    match acc.get? lbl with
    | some prev => acc.insert lbl (mergeLabelState prev ls)
    | none => acc.insert lbl ls) a

private def labelStateChanged (prev next : EscapeLabelState) : Bool :=
  prev.anyDerefStackStore != next.anyDerefStackStore ||
  next.taintedDepth.toList.any (fun (k, v) => prev.taintedDepth.get? k != some v) ||
  next.refAddrDepth.toList.any (fun (k, v) => prev.refAddrDepth.get? k != some v) ||
  next.targetMinDepth.toList.any (fun (k, v) => prev.targetMinDepth.get? k != some v) ||
  next.nonLocalPtrs.toList.any (fun k => !prev.nonLocalPtrs.contains k) ||
  next.pointsToUnknown.toList.any (fun k => !prev.pointsToUnknown.contains k) ||
  next.pointsTo.toList.any (fun (k, s) =>
    let ps := prev.pointsTo.getD k {}
    s.toList.any fun x => !ps.contains x)

private def labelMapsChanged (prev next : Std.HashMap String EscapeLabelState) : Bool :=
  next.toList.any fun (lbl, ls) =>
    match prev.get? lbl with
    | some pls => labelStateChanged pls ls
    | none => true

private def mergeChildIntoOuter (outer child : EscapeCtx) : EscapeCtx := Id.run do
  let mut td := outer.taintedDepth
  let mut rad := outer.refAddrDepth
  let mut tmd := outer.targetMinDepth
  let mut pts := outer.pointsTo
  let mut ptu := outer.pointsToUnknown
  let mut nlp := outer.nonLocalPtrs
  let outerNames := outer.localDepth.toList.map (·.1) ++ outer.localRefs.toList
  for nm in outerNames do
    if !child.declaredInScope.contains nm then
      if let some cd := child.taintedDepth.get? nm then
        td := td.insert nm ((maxOpt (td.get? nm) (some cd)).getD cd)
      if let some cr := child.refAddrDepth.get? nm then
        rad := rad.insert nm ((maxOpt (rad.get? nm) (some cr)).getD cr)
      if let some cm := child.targetMinDepth.get? nm then
        tmd := tmd.insert nm (mergeMinOpt (tmd.get? nm) cm)
      if let some cs := child.pointsTo.get? nm then
        pts := pts.insert nm (unionSet (pts.getD nm {}) cs)
      if child.pointsToUnknown.contains nm then ptu := ptu.insert nm
      if child.nonLocalPtrs.contains nm then nlp := nlp.insert nm
  return {
    outer with
    taintedDepth := td, refAddrDepth := rad, targetMinDepth := tmd, pointsTo := pts
    pointsToUnknown := ptu, nonLocalPtrs := nlp
    anyDerefStackStore := maxOpt outer.anyDerefStackStore child.anyDerefStackStore
    labelStates := mergeLabelMaps outer.labelStates child.labelStates
  }

private def escapeTaintChanged (prev next : EscapeCtx) : Bool :=
  labelStateChanged (captureLabelState prev) (captureLabelState next) ||
  labelMapsChanged prev.labelStates next.labelStates

private partial def rootVarOfExpr? : CppExpr → Option String
  | .var nm => some nm
  | .field b _ | .index b _ | .cast _ b | .staticCast _ b
  | .reinterpretCast _ b | .stdMove b => rootVarOfExpr? b
  | _ => none

private def isInlineArrayExprEsc (ctx : EscapeCtx) (e : CppExpr) : Bool :=
  match inferSimpleExprTy? ctx.sym ctx.localTys e with
  | some ty =>
    !ty.isAnyRef &&
    match unwrapCastTypedefPrep ctx.sym ty with
    | some u => (u.ty matches .array _ _) || isInplaceVecQual u
    | none => false
  | none =>
    match e with
    | .var nm => ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm
    | .field _ fld | .arrow _ fld => fldIsInlineArrInSym ctx.sym fld
    | _ => false

private def lookupCtorParamsPrep? (sym : SymbolTable) (fnNm : String) :
    Option (List ParamDecl) :=
  match sym.fnByMangled.get? fnNm with
  | some fi => some fi.params
  | none =>
    let (stem, isMem) : String × Bool :=
      if fnNm.endsWith "__mem" then ((fnNm.dropEnd 5).toString, true)
      else if fnNm.endsWith "__val" then ((fnNm.dropEnd 5).toString, false)
      else if fnNm.endsWith "__sroa" then ((fnNm.dropEnd 6).toString, false)
      else (fnNm, false)
    sym.classes.toList.findSome? fun (clsNm, ci) =>
      (ci.ctors.find? (·.mangledName == stem)).map fun c =>
        if isMem then
          let thisP : ParamDecl :=
            { ty := QualType.plain (.ptr (QualType.plain (.structTag [clsNm] false))) }
          thisP :: c.params
        else c.params

private def resolveMethodFnInfo? (sym : SymbolTable) (meth : String) : Option FnInfo :=
  let realM := stripVDispTag meth
  match sym.fnByMangled.get? meth <|> sym.fnByMangled.get? realM with
  | some fi => some fi
  | none =>
    let hits := sym.classes.toList.flatMap fun (_, ci) =>
      let byName := ci.methods.getD realM []
      let byMangled := ci.methods.toList.flatMap fun (_, ms) =>
        ms.filter fun mi => mi.mangledName == meth || mi.mangledName == realM
      (byName ++ byMangled).filterMap fun mi => sym.fnByMangled.get? mi.mangledName
    match hits with
    | [fi] => some fi
    | _ => none

mutual
  private partial def exprMayCarryNonLocalPtr (ctx : EscapeCtx) (e : CppExpr) : Bool :=
    match e with
    | .nullptr | .intLit _ _ _ | .floatLit _ | .boolLit _
    | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => false
    | .thisExpr => true
    | .var nm =>
      if ctx.localArrays.contains nm then false
      else ctx.nonLocalPtrs.contains nm || ctx.paramPtrs.contains nm || ctx.paramRefs.contains nm
    | .unary .addrOf sub => lvalTargetMinDepth ctx sub == 0
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s =>
      exprMayCarryNonLocalPtr ctx s
    | .binary .add l r => exprMayCarryNonLocalPtr ctx l || exprMayCarryNonLocalPtr ctx r
    | .binary .sub l r => exprMayCarryNonLocalPtr ctx l || exprMayCarryNonLocalPtr ctx r
    | .ternary _ t f => exprMayCarryNonLocalPtr ctx t || exprMayCarryNonLocalPtr ctx f
    | .field b fld =>
      if fldIsCArrayInSym ctx.sym fld then lvalTargetMinDepth ctx b == 0
      else exprMayCarryNonLocalPtr ctx b
    | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v | .spanMake _ v _ =>
      exprMayCarryNonLocalPtr ctx v
    | .stdCall fn _ args =>
      if isPureNonPtrStdCall fn then false
      else if isPassThrough1StdCall fn || fn == "bssl_make_span" ||
          fn == "bssl_make_const_span" then
        (args.head?.map (exprMayCarryNonLocalPtr ctx)).getD false
      else if isMultiArgValueStdCall fn then
        (stdCallValueArgs fn args).any (exprMayCarryNonLocalPtr ctx)
      else true
    | .ctorCall _ args | .tupleLit args => args.any (exprMayCarryNonLocalPtr ctx)
    | .call fn _ args =>
      let fnNm := manglePath fn
      if (fnNm.splitOn "__ctor").length > 1 then
        let ps? := lookupCtorParamsPrep? ctx.sym fnNm
        (List.range args.length).any fun k =>
          let a := args[k]!
          let isRefP := (ps?.bind (·[k]?)).map (·.ty.isAnyRef) == some true
          exprMayCarryNonLocalPtr ctx a || (isRefP && lvalTargetMinDepth ctx a == 0)
      else true
    | .arrow _ _ | .unary .deref _ | .index _ _ | .callExpr _ _
    | .methodCall _ _ _ | .arrowMethodCall _ _ _ => true
    | _ => false

  private partial def exprIsPureLocalPtr (ctx : EscapeCtx) (e : CppExpr) : Bool :=
    match e with
    | .var nm =>
      ctx.localArrays.contains nm ||
        (ctx.targetMinDepth.getD nm 0 > 0 && !ctx.nonLocalPtrs.contains nm &&
          !ctx.paramPtrs.contains nm && !ctx.paramRefs.contains nm)
    | .field b fld =>
      fldIsCArrayInSym ctx.sym fld && lvalTargetMinDepth ctx b > 0
    | .unary .addrOf sub => lvalTargetMinDepth ctx sub > 0
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s
    | .optSome _ s | .expOk _ _ (some s) | .expErr _ _ s | .spanMake _ s _ =>
      exprIsPureLocalPtr ctx s
    | .ctorCall _ args | .tupleLit args =>
      let ptrAs := args.filter fun a =>
        (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a
      !ptrAs.isEmpty && ptrAs.all (exprIsPureLocalPtr ctx)
    | .call fn _ args =>
      if (manglePath fn |>.splitOn "__ctor").length > 1 then
        let ptrAs := args.filter fun a =>
          (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a
        !ptrAs.isEmpty && ptrAs.all (exprIsPureLocalPtr ctx)
      else false
    | .stdCall fn _ args =>
      if isPassThrough1StdCall fn || fn == "bssl_make_span" ||
          fn == "bssl_make_const_span" then
        (args.head?.map (exprIsPureLocalPtr ctx)).getD false
      else if isMultiArgValueStdCall fn then
        let vs := stdCallValueArgs fn args
        !vs.isEmpty && vs.all (exprIsPureLocalPtr ctx)
      else false
    | .binary .add l r =>
      (exprIsPureLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r) ||
      (exprIsPureLocalPtr ctx r && !exprMayCarryNonLocalPtr ctx l)
    | .binary .sub l r =>
      exprIsPureLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r &&
        (exprStackDepth ctx r).isNone
    | .ternary _ t f => exprIsPureLocalPtr ctx t && exprIsPureLocalPtr ctx f
    | _ => false

  /-- Covariant minimum scope depth of any object `e` (pointer) may point to (`0` = non-local). -/
  private partial def exprTargetMinDepth (ctx : EscapeCtx) (e : CppExpr) : Nat :=
    match e with
    | .var nm =>
      if ctx.localArrays.contains nm then ctx.localDepth.getD nm 0
      else if ctx.nonLocalPtrs.contains nm || ctx.paramPtrs.contains nm ||
          ctx.paramRefs.contains nm then 0
      else ctx.targetMinDepth.getD nm 0
    | .unary .addrOf sub => lvalTargetMinDepth ctx sub
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s
    | .optSome _ s | .expOk _ _ (some s) | .expErr _ _ s | .spanMake _ s _ =>
      exprTargetMinDepth ctx s
    | .ctorCall _ args | .tupleLit args =>
      let ptrAs := args.filter fun a =>
        (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a
      match ptrAs with
      | [] => 0
      | a0 :: rest =>
        rest.foldl (fun m a => Nat.min m (exprTargetMinDepth ctx a)) (exprTargetMinDepth ctx a0)
    | .call fn _ args =>
      let fnNm := manglePath fn
      if (fnNm.splitOn "__ctor").length > 1 then
        let ps? := lookupCtorParamsPrep? ctx.sym fnNm
        let ds := (List.range args.length).filterMap fun k =>
          let a := args[k]!
          let isRefP := (ps?.bind (·[k]?)).map (·.ty.isAnyRef) == some true
          if isRefP then some (lvalTargetMinDepth ctx a)
          else if (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a then
            some (exprTargetMinDepth ctx a)
          else none
        match ds with
        | [] => 0
        | d0 :: rest => rest.foldl Nat.min d0
      else 0
    | .stdCall fn _ args =>
      if isPassThrough1StdCall fn || fn == "bssl_make_span" ||
          fn == "bssl_make_const_span" then
        (args.head?.map (exprTargetMinDepth ctx)).getD 0
      else if isMultiArgValueStdCall fn then
        match stdCallValueArgs fn args with
        | [] => 0
        | a0 :: rest =>
          rest.foldl (fun m a => Nat.min m (exprTargetMinDepth ctx a)) (exprTargetMinDepth ctx a0)
      else 0
    | .binary .add l r =>
      if exprIsPureLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r then exprTargetMinDepth ctx l
      else if exprIsPureLocalPtr ctx r && !exprMayCarryNonLocalPtr ctx l then
        exprTargetMinDepth ctx r
      else 0
    | .binary .sub l r =>
      if exprMayCarryNonLocalPtr ctx r || (exprStackDepth ctx r).isSome then 0
      else exprTargetMinDepth ctx l
    | .ternary _ t f => Nat.min (exprTargetMinDepth ctx t) (exprTargetMinDepth ctx f)
    | .field b fld =>
      if fldIsCArrayInSym ctx.sym fld then lvalTargetMinDepth ctx b else 0
    | _ => 0

  /-- Covariant MINIMUM scope depth of the storage addressed by lvalue `e` (`0` = non-local).
  NEVER reads `anyDerefStackStore`, preventing `Box & r = *bp` target-depth pollution. -/
  private partial def lvalTargetMinDepth (ctx : EscapeCtx) (e : CppExpr) : Nat :=
    match e with
    | .var nm =>
      if ctx.paramRefs.contains nm then 0
      else if ctx.localRefs.contains nm then ctx.targetMinDepth.getD nm 0
      else ctx.localDepth.getD nm 0
    | .field b _ => lvalTargetMinDepth ctx b
    | .index arr _ =>
      if isInlineArrayExprEsc ctx arr then lvalTargetMinDepth ctx arr
      else exprTargetMinDepth ctx arr
    | .unary .deref p | .arrow p _ => exprTargetMinDepth ctx p
    | .stdCall fn _ (sp :: _) =>
      if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then exprTargetMinDepth ctx sp else 0
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s => lvalTargetMinDepth ctx s
    | .ternary _ t f => Nat.min (lvalTargetMinDepth ctx t) (lvalTargetMinDepth ctx f)
    | _ => 0

  private partial def derefPointsTo (ctx : EscapeCtx) (p : CppExpr) : Std.HashSet String × Bool :=
    let (pts1, u1) := exprPointsTo ctx p
    let (pts2, u2) := pts1.toList.foldl (fun (acc, u) nm =>
      let nu := u || ctx.pointsToUnknown.contains nm || ctx.paramPtrs.contains nm ||
        ctx.paramRefs.contains nm || ctx.nonLocalPtrs.contains nm
      (unionSet acc (ctx.pointsTo.getD nm {}), nu)) ({}, u1)
    (pts2, u2 || pts1.isEmpty)

  private partial def inlineArrElemPointsTo (ctx : EscapeCtx) (e : CppExpr) :
      Std.HashSet String × Bool :=
    match e with
    | .var nm =>
      if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
        (ctx.pointsTo.getD nm {},
          ctx.pointsToUnknown.contains nm || ctx.nonLocalPtrs.contains nm)
      else exprPointsTo ctx e
    | .field b _ => inlineArrElemPointsTo ctx b
    | .index a _ =>
      if isInlineArrayExprEsc ctx a then inlineArrElemPointsTo ctx a
      else exprPointsTo ctx e
    | _ => exprPointsTo ctx e

  private partial def inlineArrElemStackDepth (ctx : EscapeCtx) (e : CppExpr) : Option Nat :=
    match e with
    | .var nm =>
      if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
        ctx.taintedDepth.get? nm
      else exprStackDepth ctx e
    | .field b _ => inlineArrElemStackDepth ctx b
    | .index a _ =>
      if isInlineArrayExprEsc ctx a then inlineArrElemStackDepth ctx a
      else exprStackDepth ctx e
    | _ => exprStackDepth ctx e

  private partial def ctorCallStackDepth (ctx : EscapeCtx) (ty : QualType)
      (args : List CppExpr) : Option Nat :=
    if !tyCanCarryPtrOrAddr ctx.sym ty then none
    else match lookupClassOfQualPrep? ctx.sym ty with
      | some ci =>
        let cands := ci.ctors.filter fun c => c.params.length >= args.length
        if cands.isEmpty then
          foldMaxOpt (args.map fun a => maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a))
        else
          let sums := cands.filterMap fun c =>
            (lookupSummaryForCall? ctx.sym ctx.fnEffs [c.mangledName]).map (c, ·)
          if sums.length == cands.length then
            foldMaxOpt (sums.map fun (c, cs) =>
              let dDir := cs.paramToRet.map fun idx =>
                match args[idx]? with
                | some a =>
                  let isRefP := (c.params[idx]?).map (·.ty.isAnyRef) == some true
                  if isRefP then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
                  else exprStackDepth ctx a
                | none => none
              let dDrf := cs.paramDerefToRet.map fun idx =>
                let isRefP := (c.params[idx]?).map (·.ty.isAnyRef) == some true
                match args[idx]? with
                | some a =>
                  if isRefP then exprStackDepth ctx a
                  else match a with
                    | .unary .addrOf sub => exprStackDepth ctx sub
                    | _ => derefValueStackDepth ctx a
                | none => none
              foldMaxOpt (dDir ++ dDrf))
          else
            foldMaxOpt ((List.range args.length).map fun k =>
              let a := args[k]!
              let anyRef := cands.any fun c => (c.params[k]?).map (·.ty.isAnyRef) == some true
              if anyRef then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
              else exprStackDepth ctx a)
      | none =>
        foldMaxOpt (args.map fun a => maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a))

  private partial def exprPointsTo (ctx : EscapeCtx) (e : CppExpr) : Std.HashSet String × Bool :=
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .optNone _ | .expOk _ _ none
    | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ => ({}, false)
    | .var nm =>
      if ctx.localArrays.contains nm then (({} : Std.HashSet String).insert nm, false)
      else
        let unk := ctx.pointsToUnknown.contains nm || ctx.paramPtrs.contains nm ||
          ctx.paramRefs.contains nm || ctx.nonLocalPtrs.contains nm
        (ctx.pointsTo.getD nm {}, unk)
    | .unary .addrOf sub => lvalPointsTo ctx sub
    | .unary .deref p | .arrow p _ => derefPointsTo ctx p
    | .unary .lognot _ => ({}, false)
    | .unary _ sub =>
      if exprMayCarryNonLocalPtr ctx sub || (exprStackDepth ctx sub).isSome then
        exprPointsTo ctx sub
      else ({}, false)
    | .field b fld =>
      if fldIsCArrayInSym ctx.sym fld then lvalPointsTo ctx b else exprPointsTo ctx b
    | .index arr _ =>
      if isInlineArrayExprEsc ctx arr then inlineArrElemPointsTo ctx arr
      else derefPointsTo ctx arr
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .stdMove s
    | .optSome _ s | .expOk _ _ (some s) | .expErr _ _ s | .spanMake _ s _ =>
      exprPointsTo ctx s
    | .ctorCall _ args | .tupleLit args =>
      let ptrAs := args.filter fun a =>
        (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a
      ptrAs.foldl (fun (acc, u) a =>
        let (ps, ua) := exprPointsTo ctx a
        (unionSet acc ps, u || ua)) ({}, false)
    | .call fn _ args =>
      let fnNm := manglePath fn
      if (fnNm.splitOn "__ctor").length > 1 then
        let ps? := lookupCtorParamsPrep? ctx.sym fnNm
        (List.range args.length).foldl (fun (acc, u) k =>
          let a := args[k]!
          let isRefP := (ps?.bind (·[k]?)).map (·.ty.isAnyRef) == some true
          if isRefP then
            let (ps2, u2) := lvalPointsTo ctx a
            (unionSet acc ps2, u || u2)
          else if (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a then
            let (ps2, u2) := exprPointsTo ctx a
            (unionSet acc ps2, u || u2)
          else (acc, u)) ({}, false)
      else ({}, true)
    | .stdCall fn _ args =>
      if isPureNonPtrStdCall fn then ({}, false)
      else if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        match args.head? with | some sp => derefPointsTo ctx sp | none => ({}, true)
      else if isPassThrough1StdCall fn || fn == "bssl_make_span" ||
          fn == "bssl_make_const_span" then
        match args.head? with | some a => exprPointsTo ctx a | none => ({}, false)
      else if isMultiArgValueStdCall fn then
        (stdCallValueArgs fn args).foldl (fun (acc, u) a =>
          let (ps, ua) := exprPointsTo ctx a
          (unionSet acc ps, u || ua)) ({}, false)
      else ({}, true)
    | .binary .add l r =>
      if exprIsPureLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r then exprPointsTo ctx l
      else if exprIsPureLocalPtr ctx r && !exprMayCarryNonLocalPtr ctx l then exprPointsTo ctx r
      else if !exprMayCarryNonLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r &&
          (exprStackDepth ctx l).isNone && (exprStackDepth ctx r).isNone then ({}, false)
      else ({}, true)
    | .binary .sub l r =>
      if exprMayCarryNonLocalPtr ctx r || (exprStackDepth ctx r).isSome then ({}, true)
      else if !exprMayCarryNonLocalPtr ctx l && (exprStackDepth ctx l).isNone then ({}, false)
      else exprPointsTo ctx l
    | .binary op l r =>
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => ({}, false)
      | _ =>
        if !exprMayCarryNonLocalPtr ctx l && !exprMayCarryNonLocalPtr ctx r &&
            (exprStackDepth ctx l).isNone && (exprStackDepth ctx r).isNone then ({}, false)
        else ({}, true)
    | .ternary _ t f =>
      let (s1, u1) := exprPointsTo ctx t
      let (s2, u2) := exprPointsTo ctx f
      (unionSet s1 s2, u1 || u2)
    | _ => ({}, true)

  private partial def lvalPointsTo (ctx : EscapeCtx) (e : CppExpr) : Std.HashSet String × Bool :=
    match e with
    | .var nm =>
      if ctx.paramRefs.contains nm then ({}, true)
      else if ctx.localRefs.contains nm then
        (ctx.pointsTo.getD nm {}, ctx.pointsToUnknown.contains nm)
      else if ctx.localDepth.contains nm then (({} : Std.HashSet String).insert nm, false)
      else ({}, true)
    | .field b _ => lvalPointsTo ctx b
    | .index arr _ =>
      if isInlineArrayExprEsc ctx arr then lvalPointsTo ctx arr
      else exprPointsTo ctx arr
    | .unary .deref p | .arrow p _ => exprPointsTo ctx p
    | .stdCall fn _ (sp :: _) =>
      if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then exprPointsTo ctx sp else ({}, true)
    | .ternary _ t f =>
      let (s1, u1) := lvalPointsTo ctx t
      let (s2, u2) := lvalPointsTo ctx f
      (unionSet s1 s2, u1 || u2)
    | _ => ({}, true)

  private partial def lvalExprStackDepth (ctx : EscapeCtx) (e : CppExpr) : Option Nat :=
    match e with
    | .var nm =>
      if ctx.localRefs.contains nm then ctx.refAddrDepth.get? nm
      else maxOpt (ctx.localDepth.get? nm) (ctx.taintedDepth.get? nm)
    | .field b _ => lvalExprStackDepth ctx b
    | .index arr _ =>
      if isInlineArrayExprEsc ctx arr then
        maxOpt (lvalExprStackDepth ctx arr) (exprStackDepth ctx arr)
      else exprStackDepth ctx arr
    | .unary .deref p | .arrow p _ => exprStackDepth ctx p
    | .stdCall fn _ args =>
      if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        match args.head? with | some sp => exprStackDepth ctx sp | none => none
      else if isPureNonPtrStdCall fn then none
      else if isPassThrough1StdCall fn then
        match args.head? with | some a => lvalExprStackDepth ctx a | none => none
      else foldMaxOpt (args.map fun a => maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a))
    | .cast _ sub | .staticCast _ sub | .reinterpretCast _ sub | .stdMove sub =>
      lvalExprStackDepth ctx sub
    | .ternary _ t f => maxOpt (lvalExprStackDepth ctx t) (lvalExprStackDepth ctx f)
    | _ => none

  private partial def derefRefValueStackDepth (ctx : EscapeCtx) (nm : String) : Option Nat :=
    let pts := ctx.pointsTo.getD nm {}
    let fromPts := foldMaxOpt (pts.toList.map fun tgt => ctx.taintedDepth.get? tgt)
    let fromUnk :=
      if ctx.pointsToUnknown.contains nm && (ctx.refAddrDepth.get? nm).isSome then
        ctx.anyDerefStackStore
      else none
    maxOpt fromPts fromUnk

  private partial def derefValueStackDepth (ctx : EscapeCtx) (p : CppExpr) : Option Nat :=
    let (pts, hasUnk) := exprPointsTo ctx p
    let fromPts := foldMaxOpt (pts.toList.map fun nm => ctx.taintedDepth.get? nm)
    let fromUnk := if hasUnk && (exprStackDepth ctx p).isSome then ctx.anyDerefStackStore else none
    maxOpt fromPts fromUnk

  private partial def exprStackDepth (ctx : EscapeCtx) (e : CppExpr) : Option Nat :=
    match e with
    | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .thisExpr => none
    | .var nm =>
      if ctx.localRefs.contains nm then derefRefValueStackDepth ctx nm
      else match ctx.taintedDepth.get? nm with
        | some d => some d
        | none =>
          if ctx.localArrays.contains nm then ctx.localDepth.get? nm else none
    | .unary .addrOf sub => lvalExprStackDepth ctx sub
    | .unary .deref p =>
      match inferSimpleExprTy? ctx.sym ctx.localTys e with
      | some ety => if tyCanCarryPtrOrAddr ctx.sym ety then derefValueStackDepth ctx p else none
      | none => derefValueStackDepth ctx p
    | .arrow p _ => derefValueStackDepth ctx p
    | .unary .lognot _ => none
    | .unary _ sub => exprStackDepth ctx sub
    | .field b fld =>
      if fldIsCArrayInSym ctx.sym fld then
        maxOpt (lvalExprStackDepth ctx b) (exprStackDepth ctx b)
      else exprStackDepth ctx b
    | .index arr _ =>
      if isInlineArrayExprEsc ctx arr then inlineArrElemStackDepth ctx arr
      else derefValueStackDepth ctx arr
    | .cast _ sub | .staticCast _ sub | .reinterpretCast _ sub | .stdMove sub =>
      exprStackDepth ctx sub
    | .binary op l r =>
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => none
      | _ => maxOpt (exprStackDepth ctx l) (exprStackDepth ctx r)
    | .ternary _ t f => maxOpt (exprStackDepth ctx t) (exprStackDepth ctx f)
    | .tupleLit es => foldMaxOpt (es.map (exprStackDepth ctx))
    | .optSome _ v | .expOk _ _ (some v) | .expErr _ _ v => exprStackDepth ctx v
    | .spanMake _ p _ => exprStackDepth ctx p
    | .stdCall fn _ args =>
      if isPureNonPtrStdCall fn then none
      else if fn == "__cpp_span_idx" || fn == "__cpp_span_at" then
        match args.head? with | some sp => derefValueStackDepth ctx sp | none => none
      else if fn == "bssl_make_span" || fn == "bssl_make_const_span" then
        foldMaxOpt (args.map fun a =>
          let isVec := match rootVarOfExpr? a with
            | some nm => ctx.localInplaceVecs.contains nm
            | none => false
          if isVec then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
          else exprStackDepth ctx a)
      else if isPassThrough1StdCall fn then
        match args.head? with | some a => exprStackDepth ctx a | none => none
      else if isMultiArgValueStdCall fn then
        foldMaxOpt ((stdCallValueArgs fn args).map (exprStackDepth ctx))
      else foldMaxOpt (args.map (exprStackDepth ctx))
    | .ctorCall ty args =>
      ctorCallStackDepth ctx ty args
    | .callExpr callee args =>
      maxOpt (exprStackDepth ctx callee) (foldMaxOpt (args.map (exprStackDepth ctx)))
    | .methodCall obj meth args | .arrowMethodCall obj meth args =>
      let isArr := e matches .arrowMethodCall _ _ _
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
      else
        let fi? := resolveMethodFnInfo? ctx.sym meth
        let isStatic := fi?.map (!·.hasThisParam) == some true
        match lookupSummaryForMethod? ctx.sym ctx.fnEffs none meth with
        | some cs =>
          let dDirect := cs.paramToRet.map fun idx =>
            if !isStatic && idx == 0 then
              if isArr then exprStackDepth ctx obj else lvalExprStackDepth ctx obj
            else
              let aIdx := if isStatic then idx else idx - 1
              match args[aIdx]? with
              | some a =>
                let isRefP := (fi?.bind (·.params[idx]?)).map (·.ty.isAnyRef) == some true
                if isRefP then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
                else exprStackDepth ctx a
              | none => none
          let dDeref := cs.paramDerefToRet.map fun idx =>
            if !isStatic && idx == 0 then
              if isArr then derefValueStackDepth ctx obj else exprStackDepth ctx obj
            else
              let aIdx := if isStatic then idx else idx - 1
              let isRefP := (fi?.bind (·.params[idx]?)).map (·.ty.isAnyRef) == some true
              match args[aIdx]? with
              | some a =>
                if isRefP then exprStackDepth ctx a
                else match a with
                  | .unary .addrOf sub => exprStackDepth ctx sub
                  | _ => derefValueStackDepth ctx a
              | none => none
          foldMaxOpt (dDirect ++ dDeref)
        | none =>
          match fi? with
          | some fi =>
            if !tyCanCarryPtrOrAddr ctx.sym fi.retTy then none
            else
              let argDs := (List.range args.length).map fun k =>
                let pIdx := if isStatic then k else k + 1
                let a := args[k]!
                let isRefP := (fi.params[pIdx]?).map (·.ty.isAnyRef) == some true
                if isRefP then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
                else exprStackDepth ctx a
              maxOpt (if isStatic then none else exprStackDepth ctx obj) (foldMaxOpt argDs)
          | none =>
            maxOpt (exprStackDepth ctx obj) (foldMaxOpt (args.map (exprStackDepth ctx)))
    | .call fn _ args =>
      let fnNm := manglePath fn
      if fn.length == 1 && (fn.head!.startsWith fnRefBindObjPfx ||
          fn.head!.startsWith fnRefCtorSentinelPfx) then
        foldMaxOpt (args.map fun a => maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a))
      else if let some cs := lookupSummaryForCall? ctx.sym ctx.fnEffs fn then
        let ps? := lookupCtorParamsPrep? ctx.sym fnNm
        let dDirect := cs.paramToRet.map fun idx =>
          match args[idx]? with
          | some a =>
            let isRefP := (ps?.bind (·[idx]?)).map (·.ty.isAnyRef) == some true
            if isRefP then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
            else exprStackDepth ctx a
          | none => none
        let dDeref := cs.paramDerefToRet.map fun idx =>
          let isRefP := (ps?.bind (·[idx]?)).map (·.ty.isAnyRef) == some true
          match args[idx]? with
          | some a =>
            if isRefP then exprStackDepth ctx a
            else match a with
              | .unary .addrOf sub => exprStackDepth ctx sub
              | _ => derefValueStackDepth ctx a
          | none => none
        foldMaxOpt (dDirect ++ dDeref)
      else if (fnNm.splitOn "__ctor").length > 1 then
        let clsNm := (fnNm.splitOn "__ctor").headD ""
        let canHold :=
          if clsNm.isEmpty then true
          else if clsNm.startsWith fnRefClsPrefix then true
          else match ctx.sym.classes.get? clsNm with
            | some _ => tyCanCarryPtrOrAddr ctx.sym (QualType.plain (.structTag [clsNm] false))
            | none => true
        if canHold then
          let ps? := lookupCtorParamsPrep? ctx.sym fnNm
          foldMaxOpt ((List.range args.length).map fun k =>
            let a := args[k]!
            let isRefP : Bool := match ps? with
              | some ps => (ps[k]?).map (·.ty.isAnyRef) == some true
              | none => true
            if isRefP then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
            else exprStackDepth ctx a)
        else none
      else match ctx.sym.fnByMangled.get? fnNm with
        | some fi =>
          if tyCanCarryPtrOrAddr ctx.sym fi.retTy then
            foldMaxOpt ((fi.params.zip args).map fun (p, a) =>
              if p.ty.isAnyRef then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
              else exprStackDepth ctx a)
          else none
        | none =>
          if isKnownSafeExternalCall fnNm then none
          else foldMaxOpt (args.map (exprStackDepth ctx))
    | _ => none
end

private inductive StoreTargetKind where
  | directLocal (nm : String) (isPartial : Bool)
  | localRef (nm : String)
  | indirectPtr (ptrExpr : CppExpr)
  | nonLocalVar
  deriving Inhabited

private partial def inlineArrRootLocalEsc? (ctx : EscapeCtx) : CppExpr → Option String
  | .var nm => some nm
  | .field b _ => inlineArrRootLocalEsc? ctx b
  | .index a _ => if isInlineArrayExprEsc ctx a then inlineArrRootLocalEsc? ctx a else none
  | _ => none

private partial def classifyLValStore (ctx : EscapeCtx) (lv : CppLVal)
    (isPartial : Bool := false) : StoreTargetKind :=
  match lv with
  | .var nm =>
    if ctx.paramRefs.contains nm then .nonLocalVar
    else if ctx.localRefs.contains nm then .localRef nm
    else if ctx.localDepth.contains nm then .directLocal nm isPartial
    else .nonLocalVar
  | .deref p | .arrow p _ => .indirectPtr p
  | .exprDot p _ => .indirectPtr (.unary .addrOf p)
  | .index arr _ =>
    if isInlineArrayExprEsc ctx arr then
      match inlineArrRootLocalEsc? ctx arr with
      | some nm =>
        if ctx.paramRefs.contains nm then .nonLocalVar
        else if ctx.localRefs.contains nm then .localRef nm
        else if ctx.localDepth.contains nm then .directLocal nm true
        else .indirectPtr (.unary .addrOf arr)
      | none => .indirectPtr (.unary .addrOf arr)
    else .indirectPtr arr
  | .dot b _ => classifyLValStore ctx b true

private def updateTargetPtrs (ctx : EscapeCtx) (tgts : Std.HashSet String) (hasUnk : Bool)
    (rhsD : Option Nat) (rhsNonLoc : Bool) (rhsTgtMin? : Option Nat)
    (rhsPts : Std.HashSet String × Bool) : EscapeCtx := Id.run do
  let mut td := ctx.taintedDepth
  let mut tmd := ctx.targetMinDepth
  let mut pts := ctx.pointsTo
  let mut nlp := ctx.nonLocalPtrs
  let mut ptu := ctx.pointsToUnknown
  for tgt in tgts.toList do
    if let some dSrc := rhsD then
      td := td.insert tgt ((maxOpt (td.get? tgt) (some dSrc)).getD dSrc)
    if rhsNonLoc then
      nlp := nlp.insert tgt
      ptu := ptu.insert tgt
      tmd := tmd.insert tgt 0
    else if let some tm := rhsTgtMin? then
      tmd := tmd.insert tgt (mergeMinOpt (tmd.get? tgt) tm)
    if !rhsPts.1.isEmpty then
      pts := pts.insert tgt (unionSet (pts.getD tgt {}) rhsPts.1)
    if rhsPts.2 then
      ptu := ptu.insert tgt
  let anyD := match rhsD with
    | some dSrc =>
      if hasUnk || tgts.isEmpty || tgts.toList.any ctx.addrTakenLocals.contains then
        maxOpt ctx.anyDerefStackStore (some dSrc)
      else ctx.anyDerefStackStore
    | none => ctx.anyDerefStackStore
  return {
    ctx with
    taintedDepth := td, targetMinDepth := tmd, pointsTo := pts
    nonLocalPtrs := nlp, pointsToUnknown := ptu, anyDerefStackStore := anyD
  }

private def checkStoreDepthIntoLVal (ctx : EscapeCtx) (lv : CppLVal) (rhsD : Option Nat)
    (rhsNonLoc : Bool) (rhsTgtMin? : Option Nat) (rhsPts : Std.HashSet String × Bool)
    (isCompound : Bool := false) : Except String EscapeCtx := do
  match classifyLValStore ctx lv with
  | .nonLocalVar =>
    if rhsD.isSome then
      throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
    return ctx
  | .indirectPtr p =>
    if let some dSrc := rhsD then
      if !exprIsPureLocalPtr ctx p then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      let dTgt := exprTargetMinDepth ctx p
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
          "outer-scope pointer (use-after-scope)")
    let (tgts, hasUnk) := exprPointsTo ctx p
    return updateTargetPtrs ctx tgts hasUnk rhsD rhsNonLoc rhsTgtMin? rhsPts
  | .localRef nm =>
    if let some dSrc := rhsD then
      let dTgt := ctx.targetMinDepth.getD nm 0
      if dTgt == 0 then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
          s!"outer-scope reference '{nm}' (use-after-scope)")
    let tgts := ctx.pointsTo.getD nm {}
    let hasUnk := ctx.pointsToUnknown.contains nm
    return updateTargetPtrs ctx tgts hasUnk rhsD rhsNonLoc rhsTgtMin? rhsPts
  | .directLocal nm isPartial =>
    if (ctx.localTys.get? nm).any (fun ty => !tyCanCarryPtrOrAddr ctx.sym ty) then
      return ctx
    if let some dSrc := rhsD then
      let dDst := ctx.localDepth.getD nm 0
      if dSrc > dDst then
        throw ("cannot assign pointer/reference to inner-scope local stack storage into " ++
          s!"outer-scope variable '{nm}' (use-after-scope)")
      let newTd :=
        if isPartial || isCompound then (maxOpt (ctx.taintedDepth.get? nm) (some dSrc)).getD dSrc
        else dSrc
      let newNlp :=
        if isPartial || isCompound then
          if rhsNonLoc then ctx.nonLocalPtrs.insert nm else ctx.nonLocalPtrs
        else
          if rhsNonLoc then ctx.nonLocalPtrs.insert nm else ctx.nonLocalPtrs.erase nm
      let newTmd := match rhsTgtMin? with
        | some tm =>
          if isPartial || isCompound then
            ctx.targetMinDepth.insert nm (mergeMinOpt (ctx.targetMinDepth.get? nm) tm)
          else ctx.targetMinDepth.insert nm tm
        | none => ctx.targetMinDepth
      let newPts :=
        if isPartial || isCompound then
          ctx.pointsTo.insert nm (unionSet (ctx.pointsTo.getD nm {}) rhsPts.1)
        else ctx.pointsTo.insert nm rhsPts.1
      let newPtu :=
        if isPartial || isCompound then
          if rhsPts.2 then ctx.pointsToUnknown.insert nm else ctx.pointsToUnknown
        else
          if rhsPts.2 then ctx.pointsToUnknown.insert nm else ctx.pointsToUnknown.erase nm
      let newAnyD :=
        if ctx.addrTakenLocals.contains nm then maxOpt ctx.anyDerefStackStore (some dSrc)
        else ctx.anyDerefStackStore
      return {
        ctx with
        taintedDepth := ctx.taintedDepth.insert nm newTd
        targetMinDepth := newTmd, pointsTo := newPts, pointsToUnknown := newPtu
        nonLocalPtrs := newNlp, anyDerefStackStore := newAnyD
      }
    else
      if isPartial || isCompound then
        let newNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert nm else ctx.nonLocalPtrs
        let newPtu := if rhsPts.2 then ctx.pointsToUnknown.insert nm else ctx.pointsToUnknown
        return { ctx with nonLocalPtrs := newNlp, pointsToUnknown := newPtu }
      else
        let newNlp := if rhsNonLoc then ctx.nonLocalPtrs.insert nm else ctx.nonLocalPtrs.erase nm
        return {
          ctx with
          taintedDepth := ctx.taintedDepth.erase nm
          targetMinDepth := ctx.targetMinDepth.erase nm
          pointsTo := ctx.pointsTo.erase nm
          pointsToUnknown := ctx.pointsToUnknown.erase nm
          nonLocalPtrs := newNlp
        }

private def checkAssignStackValue (ctx : EscapeCtx) (lv : CppLVal) (rhs : CppExpr)
    (isCompound : Bool := false) : Except String EscapeCtx := do
  let rhsD := exprStackDepth ctx rhs
  let rhsNonLoc := exprMayCarryNonLocalPtr ctx rhs
  let rhsTgtMin := exprTargetMinDepth ctx rhs
  let rhsPts := exprPointsTo ctx rhs
  checkStoreDepthIntoLVal ctx lv rhsD rhsNonLoc (some rhsTgtMin) rhsPts isCompound

private def checkStoreIntoCallArg (ctx : EscapeCtx) (dstArg : CppExpr) (isByRef : Bool)
    (rhsD : Option Nat) (rhsNonLoc : Bool) (rhsTgtMin? : Option Nat)
    (rhsPts : Std.HashSet String × Bool) : Except String EscapeCtx := do
  if isByRef then
    if let some dSrc := rhsD then
      let dTgt := lvalTargetMinDepth ctx dstArg
      if dTgt == 0 then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage into " ++
          "outer-scope object (use-after-scope)")
    let (tgts, hasUnk) := lvalPointsTo ctx dstArg
    return updateTargetPtrs ctx tgts hasUnk rhsD rhsNonLoc rhsTgtMin? rhsPts
  else
    if let some dSrc := rhsD then
      if !exprIsPureLocalPtr ctx dstArg then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      let dTgt := exprTargetMinDepth ctx dstArg
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
          "outer-scope pointer (use-after-scope)")
    let (tgts, hasUnk) := exprPointsTo ctx dstArg
    return updateTargetPtrs ctx tgts hasUnk rhsD rhsNonLoc rhsTgtMin? rhsPts

private def checkDeepStoreIntoCallArg (ctx : EscapeCtx) (dstArg : CppExpr) (isByRef : Bool)
    (dSrc : Nat) (rhsNonLoc : Bool) : Except String EscapeCtx := do
  let (hop1, unk1) := if isByRef then lvalPointsTo ctx dstArg else exprPointsTo ctx dstArg
  if unk1 || hop1.isEmpty then
    throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
  let mut cur := ctx
  let mut visited : Std.HashSet String := {}
  let mut queue : List String := []
  let mut deepTargets : Std.HashSet String := {}
  for p1 in hop1.toList do
    if cur.nonLocalPtrs.contains p1 || cur.paramPtrs.contains p1 ||
        cur.paramRefs.contains p1 || cur.pointsToUnknown.contains p1 then
      throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
    let dTgt := cur.targetMinDepth.getD p1 0
    if dTgt == 0 then
      throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
    if dSrc > dTgt then
      throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
        "outer-scope pointer (use-after-scope)")
    visited := visited.insert p1
    for p2 in (cur.pointsTo.getD p1 {}).toList do
      deepTargets := deepTargets.insert p2
      if !visited.contains p2 then
        visited := visited.insert p2
        queue := p2 :: queue
  let mut fuel := cur.pointsTo.size + cur.localDepth.size + cur.localRefs.size + 16
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let node := queue.head!
    queue := queue.tail!
    if cur.nonLocalPtrs.contains node || cur.paramPtrs.contains node ||
        cur.paramRefs.contains node || cur.pointsToUnknown.contains node then
      throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
    if cur.localRefs.contains node then
      let dTgt := cur.targetMinDepth.getD node 0
      if dTgt == 0 then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
          "outer-scope pointer (use-after-scope)")
    else match cur.localDepth.get? node with
      | some dNode =>
        if dSrc > dNode then
          throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
            "outer-scope pointer (use-after-scope)")
      | none =>
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
    let nexts := cur.pointsTo.getD node {}
    if !nexts.isEmpty then
      let dTgt := cur.targetMinDepth.getD node 0
      if dTgt == 0 then
        throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
      if dSrc > dTgt then
        throw ("cannot store pointer/reference to inner-scope local stack storage through " ++
          "outer-scope pointer (use-after-scope)")
      for nxt in nexts.toList do
        deepTargets := deepTargets.insert nxt
        if !visited.contains nxt then
          visited := visited.insert nxt
          queue := nxt :: queue
  if !queue.isEmpty then
    throw "cannot store pointer to local stack storage into non-local output (dangling pointer)"
  cur := updateTargetPtrs cur deepTargets false (some dSrc) rhsNonLoc none ({}, false)
  return cur

private def transitiveTaintedDepth (c : EscapeCtx) (seeds : Std.HashSet String)
    (initUnk : Bool) (srcHasStack : Bool) : Option Nat := Id.run do
  let mut visited : Std.HashSet String := {}
  let mut queue : List String := []
  let mut maxD : Option Nat := none
  let mut sawUnk := initUnk
  for s in seeds.toList do
    if !visited.contains s then
      visited := visited.insert s
      queue := s :: queue
  let mut fuel := c.pointsTo.size + c.localDepth.size + c.localRefs.size + 16
  while !queue.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let cur := queue.head!
    queue := queue.tail!
    maxD := maxOpt maxD (c.taintedDepth.get? cur)
    if c.pointsToUnknown.contains cur then sawUnk := true
    for nxt in (c.pointsTo.getD cur {}).toList do
      if !visited.contains nxt then
        visited := visited.insert nxt
        queue := nxt :: queue
  if !queue.isEmpty then sawUnk := true
  if sawUnk && srcHasStack then maxOpt maxD c.anyDerefStackStore else maxD

private def checkCallEscapeEffects (ctx0 : EscapeCtx) (calleeName? : Option String)
    (summary? : Option FnEscapeSummary) (paramTys? : Option (List QualType))
    (isMethodValRecv : Bool) (allArgs : List CppExpr) : Except String EscapeCtx := do
  let isRefAt (idx : Nat) : Bool :=
    (idx == 0 && isMethodValRecv) ||
    ((paramTys?.bind (·[idx]?)).map (·.isAnyRef) == some true)
  let argDirectDepth (c : EscapeCtx) (idx : Nat) (a : CppExpr) : Option Nat :=
    if idx == 0 && isMethodValRecv then lvalExprStackDepth c a
    else if isRefAt idx then maxOpt (lvalExprStackDepth c a) (exprStackDepth c a)
    else exprStackDepth c a
  let argContentDepth (c : EscapeCtx) (idx : Nat) (a : CppExpr) : Option Nat :=
    if idx == 0 && isMethodValRecv then exprStackDepth c a
    else if isRefAt idx then exprStackDepth c a
    else match a with
      | .unary .addrOf sub => exprStackDepth c sub
      | _ => derefValueStackDepth c a
  let argDerefDeepDepth (c : EscapeCtx) (idx : Nat) (a : CppExpr) : Option Nat :=
    let base := argContentDepth c idx a
    let (h1, u1) := if isRefAt idx then lvalPointsTo c a else exprPointsTo c a
    let hTrans := transitiveTaintedDepth c h1 u1 (argDirectDepth c idx a).isSome
    maxOpt base hTrans
  let argDeepDepth (c : EscapeCtx) (idx : Nat) (a : CppExpr) : Option Nat :=
    maxOpt (argDirectDepth c idx a) (argDerefDeepDepth c idx a)
  match summary? with
  | some cs =>
    let mut cur := ctx0
    for (si, di) in cs.paramToParam do
      if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
        let dSrc? := argDirectDepth cur si sArg
        let sNonLoc := exprMayCarryNonLocalPtr cur sArg
        let sTgtMin := exprTargetMinDepth cur sArg
        let sPts := exprPointsTo cur sArg
        cur ← checkStoreIntoCallArg cur dArg (isRefAt di) dSrc? sNonLoc (some sTgtMin) sPts
    for (si, di) in cs.paramDerefToParam do
      if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
        if let some dSrc := argContentDepth cur si sArg then
          cur ← checkStoreIntoCallArg cur dArg (isRefAt di) (some dSrc)
            (exprMayCarryNonLocalPtr cur sArg) none ({}, true)
    for (si, di) in cs.paramDeepStore do
      if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
        if si != di then
          if let some dSrc := argDeepDepth cur si sArg then
            cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt di) dSrc
              (exprMayCarryNonLocalPtr cur sArg)
        else if let some dSelf := argDerefDeepDepth cur si sArg then
          cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt di) dSelf
            (exprMayCarryNonLocalPtr cur sArg)
        else if let some dSrc := argDirectDepth cur si sArg then
          let (hop1, unk1) :=
            if isRefAt di then lvalPointsTo cur dArg else exprPointsTo cur dArg
          let hasPtrField := unk1 || hop1.toList.any fun p1 =>
            cur.nonLocalPtrs.contains p1 || cur.paramPtrs.contains p1 ||
            cur.paramRefs.contains p1 || cur.pointsToUnknown.contains p1 ||
            !(cur.pointsTo.getD p1 {}).isEmpty
          if hasPtrField then
            cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt di) dSrc
              (exprMayCarryNonLocalPtr cur sArg)
    for (si, di) in cs.paramDerefDeepStore do
      if let (some sArg, some dArg) := (allArgs[si]?, allArgs[di]?) then
        if let some dSrc := argDerefDeepDepth cur si sArg then
          cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt di) dSrc
            (exprMayCarryNonLocalPtr cur sArg)
    for si in cs.paramEscapesGlobal do
      if let some sArg := allArgs[si]? then
        if (argDeepDepth cur si sArg).isSome then
          throw "cannot pass pointer to local stack storage to escaping call (dangling pointer)"
    return cur
  | none =>
    if let some nm := calleeName? then
      if isKnownSafeExternalCall nm then return ctx0
    let mut cur := ctx0
    for i in [:allArgs.length] do
      let sArg := allArgs[i]!
      let srcCanCarry := match paramTys?.bind (·[i]?) with
        | some pty => tyCanCarryPtrOrAddr cur.sym pty
        | none => true
      if srcCanCarry then
        let dDir? := argDirectDepth cur i sArg
        if let some dSrc := argDeepDepth cur i sArg then
          let sNonLoc := exprMayCarryNonLocalPtr cur sArg
          let (sTgtMin?, sPts) :=
            if dDir?.isSome then (some (exprTargetMinDepth cur sArg), exprPointsTo cur sArg)
            else (none, ({}, true))
          for j in [:allArgs.length] do
            let dArg := allArgs[j]!
            if dArg == .nullptr then continue
            let dPty? := paramTys?.bind (·[j]?)
            let isByValDst := dPty?.any isByValAggQual
            let canRecv := match dPty? with
              | some pty => canReceiveStackStore cur.sym pty
              | none =>
                (j == 0 && isMethodValRecv) ||
                (dArg matches .unary .addrOf _) ||
                exprMayCarryNonLocalPtr cur dArg ||
                (exprStackDepth cur dArg).isSome
            if canRecv && (j != i || isByValDst) then
              cur ← checkStoreIntoCallArg cur dArg (isRefAt j) (some dSrc) sNonLoc
                sTgtMin? sPts
            let canDeepRecv := match dPty? with
              | some pty => canDeepReceiveStackStore cur.sym pty
              | none =>
                let (hop1, unk1) :=
                  if isRefAt j then lvalPointsTo cur dArg else exprPointsTo cur dArg
                !unk1 && !hop1.isEmpty && hop1.toList.any fun p1 =>
                  cur.nonLocalPtrs.contains p1 || cur.paramPtrs.contains p1 ||
                  cur.paramRefs.contains p1 || cur.pointsToUnknown.contains p1 ||
                  cur.targetMinDepth.contains p1 || !(cur.pointsTo.getD p1 {}).isEmpty
            if canDeepRecv then
              if j != i then
                cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt j) dSrc sNonLoc
              else if let some dSelf := argDerefDeepDepth cur i sArg then
                cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt j) dSelf sNonLoc
              else
                let (hop1, unk1) :=
                  if isRefAt j then lvalPointsTo cur dArg else exprPointsTo cur dArg
                let hasPtrField := unk1 || hop1.toList.any fun p1 =>
                  cur.nonLocalPtrs.contains p1 || cur.paramPtrs.contains p1 ||
                  cur.paramRefs.contains p1 || cur.pointsToUnknown.contains p1 ||
                  !(cur.pointsTo.getD p1 {}).isEmpty
                if hasPtrField then
                  cur ← checkDeepStoreIntoCallArg cur dArg (isRefAt j) dSrc sNonLoc
    return cur

private partial def checkEscapeCallsInExpr (ctx0 : EscapeCtx) (e : CppExpr) :
    Except String EscapeCtx := do
  match e with
  | .sizeofExpr _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _ => pure ctx0
  | .call fn _ args =>
    let mut cur := ctx0
    for a in args do cur ← checkEscapeCallsInExpr cur a
    let fnNm := manglePath fn
    let fi? := cur.sym.fnByMangled.get? fnNm
    let pTys? := fi?.map fun fi => fi.params.map (·.ty)
    let sum? := lookupSummaryForCall? cur.sym cur.fnEffs fn
    checkCallEscapeEffects cur (some fnNm) sum? pTys? false args
  | .methodCall obj meth args | .arrowMethodCall obj meth args =>
    let isVal := e matches .methodCall _ _ _
    let mut cur ← checkEscapeCallsInExpr ctx0 obj
    for a in args do cur ← checkEscapeCallsInExpr cur a
    let fi? := resolveMethodFnInfo? cur.sym meth
    let pTys? := fi?.map fun fi => fi.params.map (·.ty)
    let isStatic := fi?.map (!·.hasThisParam) == some true
    let sum? := lookupSummaryForMethod? cur.sym cur.fnEffs none meth
    let effArgs := if isStatic then args else obj :: args
    let effIsVal := if isStatic then false else isVal
    checkCallEscapeEffects cur (some meth) sum? pTys? effIsVal effArgs
  | .callExpr callee args =>
    let mut cur ← checkEscapeCallsInExpr ctx0 callee
    for a in args do cur ← checkEscapeCallsInExpr cur a
    checkCallEscapeEffects cur none none none false args
  | .stdCall fn _ args =>
    let mut cur := ctx0
    for a in args do cur ← checkEscapeCallsInExpr cur a
    if fn == "__cpp_placement_move" then
      if let [dstE, srcE] := args then
        let rhsD := exprStackDepth cur srcE
        let rhsNonLoc := exprMayCarryNonLocalPtr cur srcE
        let rhsTgtMin := exprTargetMinDepth cur srcE
        let rhsPts := exprPointsTo cur srcE
        cur ← checkStoreIntoCallArg cur dstE true rhsD rhsNonLoc (some rhsTgtMin) rhsPts
    pure cur
  | .ctorCall _ args | .tupleLit args =>
    let mut cur := ctx0
    for a in args do cur ← checkEscapeCallsInExpr cur a
    pure cur
  | .unary _ sub | .field sub _ | .arrow sub _ | .cast _ sub
  | .staticCast _ sub | .reinterpretCast _ sub | .stdMove sub
  | .optSome _ sub | .expOk _ _ (some sub) | .expErr _ _ sub =>
    checkEscapeCallsInExpr ctx0 sub
  | .binary _ l r | .index l r | .spanMake _ l r =>
    let c1 ← checkEscapeCallsInExpr ctx0 l
    checkEscapeCallsInExpr c1 r
  | .ternary c t f =>
    let c1 ← checkEscapeCallsInExpr ctx0 c
    let c2 ← checkEscapeCallsInExpr c1 t
    let c3 ← checkEscapeCallsInExpr c1 f
    pure (mergeChildIntoOuter c2 c3)
  | _ => pure ctx0

private def checkEscapeCallsInLVal (ctx0 : EscapeCtx) (lv : CppLVal) : Except String EscapeCtx :=
  match lv with
  | .var _ => pure ctx0
  | .deref p | .arrow p _ | .exprDot p _ => checkEscapeCallsInExpr ctx0 p
  | .index a i => do
    let c1 ← checkEscapeCallsInExpr ctx0 a
    checkEscapeCallsInExpr c1 i
  | .dot b _ => checkEscapeCallsInLVal ctx0 b

private def ctorArgsStackDepth (ctx : EscapeCtx) (ty : QualType) (args : List CppExpr) :
    Option Nat :=
  if !tyCanCarryPtrOrAddr ctx.sym ty then none
  else match args with
    | [.call fn _ realArgs] =>
      if (manglePath fn |>.splitOn "__ctor").length > 1 then
        exprStackDepth ctx (.call fn false realArgs)
      else ctorCallStackDepth ctx ty args
    | _ => ctorCallStackDepth ctx ty args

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
  let maxIter := ctx0.localDepth.size + ctx0.localRefs.size + 8
  let mut cur := ctx0
  for _ in [:maxIter] do
    let innerOut ← stepBody (enterEscapeScope cur)
    let merged := mergeChildIntoOuter cur innerOut
    if !escapeTaintChanged cur merged then
      return merged
    cur := merged
  throw "stack escape analysis did not converge in loop"

private partial def stmtHasGotoOrLabel : CppStmt → Bool
  | .gotoStmt _ | .labelStmt _ _ => true
  | s => AstMap.anyStmtChildren (fun _ => false) (fun _ => false) stmtHasGotoOrLabel s

private partial def countStmts (s : CppStmt) : Nat :=
  AstMap.foldStmtChildren (fun a _ => a) (fun a _ => a) (fun a sub => a + countStmts sub) 1 s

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
      let cur ← match init with
        | .expr e => checkEscapeCallsInExpr ctx e
        | .ctorArgs args => do
          let mut c := ctx
          for a in args do c ← checkEscapeCallsInExpr c a
          pure c
        | .zeroInit => pure ctx
      let isArr := !ty.isRef && (ty.ty matches .array _ _)
      let isVec := !ty.isRef && isInplaceVecQual ty
      let canHold := ty.isRef || tyCanCarryPtrOrAddr cur.sym ty
      let taintD : Option Nat :=
        if ty.isRef then none
        else match init with
          | .expr e => exprStackDepth cur e
          | .ctorArgs args => ctorArgsStackDepth cur ty args
          | .zeroInit => none
      let refAddrD : Option Nat :=
        if !ty.isRef then none
        else match init with
          | .expr e => maxOpt (lvalExprStackDepth cur e) (exprStackDepth cur e)
          | _ => none
      let ctorPtrArgs (args : List CppExpr) : List CppExpr :=
        let realAs := args.flatMap fun
          | .call [fn] _ rs => if (fn.splitOn "__ctor").length > 1 then rs else [.call [fn] true rs]
          | a => [a]
        realAs.filter fun a => (exprStackDepth cur a).isSome || exprMayCarryNonLocalPtr cur a
      let tgtMin? : Option Nat := match init with
        | .expr e =>
          if ty.isRef then some (lvalTargetMinDepth cur e)
          else if canHold then some (exprTargetMinDepth cur e)
          else none
        | .ctorArgs [.call fn _ rs] =>
          if canHold && (manglePath fn |>.splitOn "__ctor").length > 1 then
            some (exprTargetMinDepth cur (.call fn true rs))
          else if canHold then
            match ctorPtrArgs [.call fn true rs] with
            | [] => none
            | a0 :: rest =>
              some (rest.foldl (fun acc a => Nat.min acc (exprTargetMinDepth cur a))
                (exprTargetMinDepth cur a0))
          else none
        | .ctorArgs args =>
          if canHold then
            match ctorPtrArgs args with
            | [] => none
            | a0 :: rest =>
              some (rest.foldl (fun acc a => Nat.min acc (exprTargetMinDepth cur a))
                (exprTargetMinDepth cur a0))
          else none
        | _ => none
      let (pts, ptsUnk) : Std.HashSet String × Bool := match init with
        | .expr e =>
          if ty.isRef then lvalPointsTo cur e
          else if canHold then exprPointsTo cur e
          else ({}, false)
        | .ctorArgs [.call fn _ rs] =>
          if canHold && (manglePath fn |>.splitOn "__ctor").length > 1 then
            exprPointsTo cur (.call fn true rs)
          else if canHold then
            (ctorPtrArgs [.call fn true rs]).foldl (fun (ps, u) a =>
              let (ps2, u2) := exprPointsTo cur a
              (unionSet ps ps2, u || u2)) ({}, false)
          else ({}, false)
        | .ctorArgs args =>
          if canHold then
            (ctorPtrArgs args).foldl (fun (ps, u) a =>
              let (ps2, u2) := exprPointsTo cur a
              (unionSet ps ps2, u || u2)) ({}, false)
          else ({}, false)
        | _ => ({}, false)
      let isNonLoc := canHold && match init with
        | .expr e => exprMayCarryNonLocalPtr cur e
        | .ctorArgs [.call fn _ rs] =>
          if (manglePath fn |>.splitOn "__ctor").length > 1 then
            exprMayCarryNonLocalPtr cur (.call fn true rs)
          else (ctorPtrArgs [.call fn true rs]).any (exprMayCarryNonLocalPtr cur)
        | .ctorArgs args => (ctorPtrArgs args).any (exprMayCarryNonLocalPtr cur)
        | _ => false
      let isNonLocRef := ty.isRef && (tgtMin? == some 0) && refAddrD.isNone
      let next : EscapeCtx := {
        cur with
        paramPtrs := cur.paramPtrs.erase nm
        paramRefs := if isNonLocRef then cur.paramRefs.insert nm else cur.paramRefs.erase nm
        nonLocalPtrs :=
          if isNonLoc || isNonLocRef then cur.nonLocalPtrs.insert nm
          else cur.nonLocalPtrs.erase nm
        localDepth :=
          if ty.isRef then cur.localDepth.erase nm else cur.localDepth.insert nm cur.curDepth
        localRefs := if ty.isRef then cur.localRefs.insert nm else cur.localRefs.erase nm
        localArrays := if isArr then cur.localArrays.insert nm else cur.localArrays.erase nm
        localInplaceVecs :=
          if isVec then cur.localInplaceVecs.insert nm else cur.localInplaceVecs.erase nm
        localTys := cur.localTys.insert nm ty
        taintedDepth := match taintD with
          | some d => cur.taintedDepth.insert nm d
          | none => cur.taintedDepth.erase nm
        refAddrDepth := match refAddrD with
          | some d => cur.refAddrDepth.insert nm d
          | none => cur.refAddrDepth.erase nm
        targetMinDepth := match tgtMin? with
          | some m => cur.targetMinDepth.insert nm m
          | none => cur.targetMinDepth.erase nm
        pointsTo := if pts.isEmpty then cur.pointsTo.erase nm else cur.pointsTo.insert nm pts
        pointsToUnknown :=
          if ptsUnk then cur.pointsToUnknown.insert nm else cur.pointsToUnknown.erase nm
        declaredInScope := cur.declaredInScope.insert nm
        anyDerefStackStore :=
          match taintD with
          | some d =>
            if cur.addrTakenLocals.contains nm then maxOpt cur.anyDerefStackStore (some d)
            else cur.anyDerefStackStore
          | none => cur.anyDerefStackStore
      }
      pure next
    | .autoDecl ty nm initE =>
      checkEscapeStmt ctx retTy (.decl ty nm (.expr initE))
    | .ctorDecl ty nm args =>
      checkEscapeStmt ctx retTy (.decl ty nm (.ctorArgs args))
    | .assign lv op? rhs =>
      let c1 ← checkEscapeCallsInLVal ctx lv
      let c2 ← checkEscapeCallsInExpr c1 rhs
      checkAssignStackValue c2 lv rhs (isCompound := op?.isSome)
    | .exprStmt e =>
      checkEscapeCallsInExpr ctx e
    | .callStmt tgts fn _ args =>
      let mut cur ← checkEscapeCallsInExpr ctx (.call fn false args)
      if let [fnNm] := fn then
        if fnNm.endsWith "__mem" && (fnNm.splitOn "__ctor").length > 1 &&
            (lookupSummaryForCall? cur.sym cur.fnEffs fn).isNone then
          if let thisArg :: realArgs := args then
            let ps? := (lookupCtorParamsPrep? cur.sym fnNm).map (·.drop 1)
            let dSrc? := foldMaxOpt ((List.range realArgs.length).map fun k =>
              let a := realArgs[k]!
              let isRefP : Bool := match ps? with
                | some ps => (ps[k]?).map (·.ty.isAnyRef) == some true
                | none => true
              if isRefP then maxOpt (lvalExprStackDepth cur a) (exprStackDepth cur a)
              else exprStackDepth cur a)
            if let some dSrc := dSrc? then
              cur ← checkStoreIntoCallArg cur thisArg false (some dSrc) false none ({}, false)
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
      let argD := exprStackDepth cur (.call fn false args)
      for idx in [:tgts.length] do
        let t := tgts[idx]!
        let tgtCanHold := match retTys[idx]? with
          | some rt => tyCanCarryPtrOrAddr cur.sym rt
          | none =>
            match t with
            | .decl dty _ => tyCanCarryPtrOrAddr cur.sym dty
            | _ => false
        match t with
        | .decl dty nm =>
          let canHold := tyCanCarryPtrOrAddr cur.sym dty
          let td := if canHold && tgtCanHold then argD else none
          cur := {
            cur with
            paramPtrs := cur.paramPtrs.erase nm
            paramRefs := cur.paramRefs.erase nm
            nonLocalPtrs :=
              if canHold then cur.nonLocalPtrs.insert nm else cur.nonLocalPtrs.erase nm
            localDepth := cur.localDepth.insert nm cur.curDepth
            localRefs := cur.localRefs.erase nm
            localArrays := cur.localArrays.erase nm
            localInplaceVecs := cur.localInplaceVecs.erase nm
            localTys := cur.localTys.insert nm dty
            taintedDepth := match td with
              | some d => cur.taintedDepth.insert nm d
              | none => cur.taintedDepth.erase nm
            refAddrDepth := cur.refAddrDepth.erase nm
            targetMinDepth := cur.targetMinDepth.erase nm
            pointsTo := cur.pointsTo.erase nm
            pointsToUnknown :=
              if canHold then cur.pointsToUnknown.insert nm else cur.pointsToUnknown.erase nm
            declaredInScope := cur.declaredInScope.insert nm
            anyDerefStackStore :=
              match td with
              | some d =>
                if cur.addrTakenLocals.contains nm then maxOpt cur.anyDerefStackStore (some d)
                else cur.anyDerefStackStore
              | none => cur.anyDerefStackStore
          }
        | .lval lv =>
          if tgtCanHold && argD.isSome then
            cur ← checkStoreDepthIntoLVal cur lv argD true (some 0) ({}, true) true
        | .discard => pure ()
      pure cur
    | .ifStmt cond t e? =>
      let c1 ← checkEscapeCallsInExpr ctx cond
      let tOut ← checkEscapeStmt (enterEscapeScope c1) retTy t
      let mergedT := mergeChildIntoOuter c1 tOut
      match e? with
      | some el =>
        let eOut ← checkEscapeStmt (enterEscapeScope c1) retTy el
        pure (mergeChildIntoOuter mergedT eOut)
      | none => pure mergedT
    | .whileStmt cond b =>
      checkEscapeLoop ctx fun inner => do
        let c1 ← checkEscapeCallsInExpr inner cond
        checkEscapeStmt c1 retTy b
    | .doWhileStmt b cond =>
      checkEscapeLoop ctx fun inner => do
        let bOut ← checkEscapeStmt inner retTy b
        checkEscapeCallsInExpr bOut cond
    | .forStmt i? cond? st? b =>
      let fBase := enterEscapeScope ctx
      let fCtx ← match i? with
        | some (.block ss) => checkEscapeStmtList fBase retTy ss
        | some i => checkEscapeStmt fBase retTy i
        | none => pure fBase
      let fAfter ← checkEscapeLoop fCtx fun inner => do
        let c1 ← match cond? with
          | some c => checkEscapeCallsInExpr inner c
          | none => pure inner
        let bOut ← checkEscapeStmt c1 retTy b
        match st? with
        | some st => checkEscapeStmt bOut retTy st
        | none => pure bOut
      pure (mergeChildIntoOuter ctx fAfter)
    | .switchStmt scrut arms =>
      let mut acc ← checkEscapeCallsInExpr ctx scrut
      for arm in arms do
        let armOut ← checkEscapeStmtList (enterEscapeScope acc) retTy arm.body
        acc := mergeChildIntoOuter acc armOut
      pure acc
    | .gotoStmt lbl =>
      let curSt := captureLabelState ctx
      let merged := match ctx.labelStates.get? lbl with
        | some prev => mergeLabelState prev curSt
        | none => curSt
      pure { ctx with labelStates := ctx.labelStates.insert lbl merged }
    | .labelStmt lbl inner =>
      let c1 := match ctx.labelStates.get? lbl with
        | some lst => mergeLabelStateIntoCtx ctx lst
        | none => ctx
      checkEscapeStmt c1 retTy inner
    | .retStmt vals =>
      let mut cur := ctx
      for v in vals do cur ← checkEscapeCallsInExpr cur v
      match retTy.ty, vals with
      | .tuple ts, vs =>
        for (t, v) in ts.zip vs do
          checkRetValueEscape cur t v
      | _, vs =>
        for v in vs do
          checkRetValueEscape cur retTy v
      pure cur
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      checkEscapeCallsInExpr ctx c
    | _ => pure ctx
end

/-- Verify that a function body does not return pointers, references, `function_ref`s, or wrapper
aggregates referencing local stack storage, store stack-derived addresses through non-local
pointers/references, or assign inner-scope stack addresses into outer-scope variables. -/
def checkNoStackPointerEscape (sym : SymbolTable) (retTy : QualType) (params : List ParamDecl)
    (body : List CppStmt) (fnEffs : FnEscapeEffects := {}) : Except String Unit := do
  let mut pPtrs : Std.HashSet String := {}
  let mut pRefs : Std.HashSet String := {}
  let mut nlPtrs : Std.HashSet String := {}
  let mut locD : Std.HashMap String Nat := {}
  let mut locTys : Std.HashMap String QualType := {}
  for p in params do
    if let some nm := p.name then
      locTys := locTys.insert nm p.ty
      if p.ty.isAnyRef then
        pRefs := pRefs.insert nm
        nlPtrs := nlPtrs.insert nm
      else
        locD := locD.insert nm 1
        if p.ty.isPtr || tyCanContainStackRef sym p.ty then
          pPtrs := pPtrs.insert nm
          nlPtrs := nlPtrs.insert nm
  let addrTaken := collectBodyImplicitAddrTaken sym retTy.isAnyRef [] body
  let ctx0 : EscapeCtx := {
    sym, fnEffs, curDepth := 1
    paramPtrs := pPtrs, paramRefs := pRefs, nonLocalPtrs := nlPtrs, localDepth := locD
    localTys := locTys, addrTakenLocals := addrTaken
  }
  if body.any stmtHasGotoOrLabel then
    let totalStmts := body.foldl (fun a s => a + countStmts s) 0
    let maxIter := totalStmts + locD.size + 20
    let mut ls : Std.HashMap String EscapeLabelState := {}
    for _ in [:maxIter] do
      let out ← checkEscapeStmtList { ctx0 with labelStates := ls } retTy body
      if !labelMapsChanged ls out.labelStates then
        return ()
      ls := out.labelStates
    throw "stack escape analysis did not converge in goto/label CFG"
  else
    let _ ← checkEscapeStmtList ctx0 retTy body
    pure ()

/-- Whole-TU stack-pointer escape analysis with interprocedural call/method summaries. -/
def checkNoStackPointerEscapeUnit (sym : SymbolTable) (unit : CppUnit) : Except String Unit := do
  let fnEffs ← computeFnEscapeEffects sym unit
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if let some body := fd.body then
        checkNoStackPointerEscape sym fd.retTy fd.params body fnEffs
    | .classDecl cd =>
      let clsTy := QualType.plain (.structTag [cd.name] false)
      for m in cd.methods do
        if let some body := m.body then
          let ps : List ParamDecl :=
            if m.isStatic then m.params
            else
              let inner : QualType := { clsTy with isConst := m.isConst }
              { ty := QualType.plain (.ptr inner), name := some "this" } :: m.params
          checkNoStackPointerEscape sym m.retTy ps body fnEffs
      for c in cd.ctors do
        if c.body.isSome || !c.inits.isEmpty then
          let thisP : ParamDecl := { ty := QualType.plain (.ptr clsTy), name := some "this" }
          let initStmts : List CppStmt := c.inits.flatMap fun mi =>
            mi.args.map fun a => CppStmt.assign (.arrow .thisExpr mi.fieldName) none a
          checkNoStackPointerEscape sym (QualType.plain .void) (thisP :: c.params)
            (initStmts ++ c.body.getD []) fnEffs
      if let some dt := cd.dtor then
        if let some body := dt.body then
          let thisP : ParamDecl := { ty := QualType.plain (.ptr clsTy), name := some "this" }
          checkNoStackPointerEscape sym (QualType.plain .void) [thisP] body fnEffs
    | _ => pure ()

end LeanQbe.T.Frontend.C0.Cpp
