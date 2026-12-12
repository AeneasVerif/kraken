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

/-- Collect all data-member names across every class in `sym`. -/
def allClassFieldNames (sym : SymbolTable) : Std.HashSet String :=
  sym.classes.toList.foldl (fun acc (_, ci) =>
    ci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name) acc) {}

private def shortSymNamePrep (nm : String) : String :=
  (nm.splitOn "__").getLastD nm

private partial def unwrapCastTypedefPrep (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 8) : QualType :=
  if fuel == 0 then qt
  else match qt.ty with
  | .named p _ =>
    let nm := manglePath p
    match sym.typedefs.get? nm with
    | some tgt => unwrapCastTypedefPrep sym { tgt with isConst := qt.isConst || tgt.isConst }
        (fuel - 1)
    | none =>
      match p with
      | [short] =>
        match sym.typedefs.toList.find? (fun (k, _) => shortSymNamePrep k == short) with
        | some (_, tgt) =>
          unwrapCastTypedefPrep sym { tgt with isConst := qt.isConst || tgt.isConst } (fuel - 1)
        | none => qt
      | _ => qt
  | _ => qt

private partial def qualTypeHasMutableFieldInCast (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 16) : Bool :=
  if fuel == 0 then true
  else if qualTypeHasMutableField sym qt fuel then true
  else match qt.ty with
  | .array e _ => qualTypeHasMutableFieldInCast sym e (fuel - 1)
  | .anonAggregate _ flds =>
    flds.any fun f => f.isMutable || qualTypeHasMutableFieldInCast sym f.ty (fuel - 1)
  | .structTag [short] _ | .unionTag [short] _ | .named [short] _ =>
    if sym.classes.contains short || sym.typedefs.contains short then false
    else
      sym.classes.toList.any (fun (k, ci) =>
        shortSymNamePrep k == short && classHasMutableField sym ci.fields (fuel - 1)) ||
      sym.typedefs.toList.any (fun (k, tgt) =>
        shortSymNamePrep k == short && qualTypeHasMutableFieldInCast sym tgt (fuel - 1))
  | _ => false

private def isMutablePtrCastTarget (sym : SymbolTable) (tgt : QualType) : Bool :=
  let qt := unwrapCastTypedefPrep sym tgt
  match qt.ty with
  | .ptr inner | .ref inner =>
    !inner.isConst || qualTypeHasMutableFieldInCast sym inner
  | _ => false

/-- True iff `e` contains a `reinterpret_cast`, `static_cast`, or C-style cast to a non-const
pointer/reference type or to a pointer/reference to a type with `mutable` fields. -/
partial def exprHasMutablePtrCast (sym : SymbolTable) : CppExpr → Bool
  | .reinterpretCast tgt sub | .staticCast tgt sub | .cast tgt sub =>
    isMutablePtrCastTarget sym tgt || exprHasMutablePtrCast sym sub
  | e => AstMap.anyExprChildren (exprHasMutablePtrCast sym) e

private def lvalHasMutablePtrCast (sym : SymbolTable) (lv : CppLVal) : Bool :=
  AstMap.anyLValExprs (exprHasMutablePtrCast sym) lv

/-- True iff `s` contains any cast to a non-const or `mutable`-bearing pointer/reference type. -/
partial def stmtHasMutablePtrCast (sym : SymbolTable) (s : CppStmt) : Bool :=
  AstMap.anyStmtChildren (exprHasMutablePtrCast sym) (lvalHasMutablePtrCast sym)
    (stmtHasMutablePtrCast sym) s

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
      match (unwrapCastTypedefPrep sym pt.stripRef).ty with
      | .ptr inn | .uniquePtr inn =>
        (lookupClassOfQualPrep? sym (unwrapCastTypedefPrep sym inn)).bind fun ci =>
          lookupFieldTyInClass? sym ci fld
      | _ => none
  | .index a _ =>
    (inferSimpleExprTy? sym localTys a).bind fun aty =>
      match (unwrapCastTypedefPrep sym aty.stripRef).ty with
      | .ptr el | .array el _ | .span el | .boringArray el | .inplaceVector el _ => some el
      | _ => none
  | .unary .deref p =>
    (inferSimpleExprTy? sym localTys p).bind fun pt =>
      match (unwrapCastTypedefPrep sym pt.stripRef).ty with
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

/-- Collect local/parameter/field types across `params` and `body` for pre-Pass-3 alias scanning. -/
def collectBodyLocalTys (sym : SymbolTable) (seedTys : Std.HashMap String QualType)
    (params : List ParamDecl) (body : List CppStmt) : Std.HashMap String QualType :=
  let pMap := params.foldl (fun m p =>
    match p.name with | some nm => m.insert nm p.ty | none => m) seedTys
  body.foldl (collectLocalDeclTysStmt sym) pMap

private partial def clsTagsOfQualPrep (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 16) : List String :=
  if fuel == 0 then []
  else match qt.stripRef.ty with
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let full := manglePath p
      let own := match p.getLast? with
        | some last => if last == full then [full] else [full, last]
        | none => if full.isEmpty then [] else [full]
      if sym.classes.contains full then own
      else
        let direct := match sym.typedefs.get? full with
          | some tgt => clsTagsOfQualPrep sym tgt (fuel - 1)
          | none => []
        let byShort := match p with
          | [short] =>
            sym.typedefs.toList.flatMap fun (k, tgt) =>
              if shortSymNamePrep k == short then clsTagsOfQualPrep sym tgt (fuel - 1) else []
          | _ => []
        dedupStr (own ++ direct ++ byShort)
    | .array elem _ | .arrayExpr elem _ | .optional elem | .uniquePtr elem | .boringArray elem
    | .inplaceVector elem _ | .inplaceVectorExpr elem _ =>
      clsTagsOfQualPrep sym elem (fuel - 1)
    | .expected ok err =>
      dedupStr (clsTagsOfQualPrep sym ok (fuel - 1) ++ clsTagsOfQualPrep sym err (fuel - 1))
    | .tuple ts =>
      dedupStr (ts.flatMap fun t => clsTagsOfQualPrep sym t (fuel - 1))
    | .anonAggregate _ flds =>
      dedupStr (flds.flatMap fun f => clsTagsOfQualPrep sym f.ty (fuel - 1))
    | _ => []

private def isSimpleScalarQualPrep (sym : SymbolTable) (qt : QualType) : Bool :=
  let u := unwrapCastTypedefPrep sym qt.stripRef
  match u.ty with
  | .void | .bool | .int _ _ | .f64 | .ptr _ | .fnPtr _ _ | .enumTag _ _ | .nullptrTy => true
  | .named [nm] _ => sym.enums.contains nm
  | _ => false

private def unaryOpTag? : UnaryOp → List String
  | .neg => ["#op:op_neg"]
  | .bitnot => ["#op:op_bitnot"]
  | .lognot => ["#op:op_lognot", "#op:op_bool"]
  | .deref => ["#op:op_deref"]
  | _ => []

private def binOpTag? : BinOp → List String
  | .add => ["#op:op_add"] | .sub => ["#op:op_sub"] | .mul => ["#op:op_mul"]
  | .div => ["#op:op_div"] | .mod => ["#op:op_mod"]
  | .bitand => ["#op:op_bitand"] | .bitor => ["#op:op_bitor"] | .bitxor => ["#op:op_bitxor"]
  | .shl => ["#op:op_shl"] | .shr => ["#op:op_shr"]
  | .eq => ["#op:op_eq"] | .ne => ["#op:op_ne"] | .lt => ["#op:op_lt"]
  | .le => ["#op:op_le"] | .gt => ["#op:op_gt"] | .ge => ["#op:op_ge"]
  | .logand | .logor => ["#op:op_bool"]

/-- Collect direct, operator (`#op:*`), and indirect/callable (`#indirect`) call stems in `e`. -/
partial def collectDirectCallStemsExpr (sym : SymbolTable)
    (localTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String)
    (e : CppExpr) : List String :=
  let own : List String := match e with
    | .unary op _ => unaryOpTag? op
    | .binary op _ _ => binOpTag? op
    | .ternary _ _ _ => ["#op:op_bool"]
    | .cast ty _ | .staticCast ty _ => if ty.ty == .bool then ["#op:op_bool"] else []
    | .index _ _ => ["#op:op_index"]
    | .arrow _ _ => ["#op:op_arrow"]
    | .callExpr _ _ => ["#op:op_call", "#indirect"]
    | .call fn _ _ =>
      let rawTok := match fn.getLast? with | some r => [s!"#raw:{r}"] | none => []
      let indTok := match fn with
        | [nm] => if locNms.contains nm then ["#op:op_call", "#indirect"] else []
        | _ => []
      let dtorTok :=
        if fn.length >= 2 && fn.getLast? == some "destroy" then
          (clsTagsOfQualPrep sym (QualType.plain (.named fn.dropLast false))).map fun c =>
            s!"#dtor:{c}"
        else []
      [manglePath fn] ++ rawTok ++ indTok ++ dtorTok
    | .stdCall fn tyArgs args =>
      if fn == "cpp0::destroy" then
        let tyTags := tyArgs.flatMap (clsTagsOfQualPrep sym)
        let argTags := match args.head?.bind (inferSimpleExprTy? sym localTys) with
          | some pt =>
            match (unwrapCastTypedefPrep sym pt.stripRef).ty with
            | .ptr inn | .uniquePtr inn => clsTagsOfQualPrep sym inn
            | _ => clsTagsOfQualPrep sym pt
          | none => []
        let tags := dedupStr (tyTags ++ argTags)
        if tags.isEmpty then ["#any_dtor"] else tags.map fun c => s!"#dtor:{c}"
      else if fn == "bssl_make_unique" then
        let tags := tyArgs.flatMap (clsTagsOfQualPrep sym)
        if tags.isEmpty then ["#any_ctor", "#any_dtor"]
        else tags.flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
      else if fn == "min" || fn == "max" || fn == "clamp" || fn == "find" then
        ["#op:op_lt", "#op:op_eq"]
      else if fn == "swap" then
        ["#op:op_assign", "#any_ctor", "#any_dtor"]
      else []
    | .methodCall _ m _ =>
      let indTok := if allFlds.contains m then ["#op:op_call", "#indirect"] else []
      [m, s!"#meth:{m}"] ++ indTok
    | .arrowMethodCall _ m _ =>
      let indTok := if allFlds.contains m then ["#op:op_call", "#indirect"] else []
      ["#op:op_arrow", m, s!"#meth:{m}"] ++ indTok
    | .ctorCall ty _ =>
      (clsTagsOfQualPrep sym ty).flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
    | _ => []
  AstMap.foldExprChildren
    (fun acc sub => acc ++ collectDirectCallStemsExpr sym localTys locNms allFlds sub) own e

private partial def collectDirectCallStemsLVal (sym : SymbolTable)
    (localTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String) :
    CppLVal → List String
  | .index a i =>
    ["#op:op_index"] ++ collectDirectCallStemsExpr sym localTys locNms allFlds a ++
      collectDirectCallStemsExpr sym localTys locNms allFlds i
  | .deref p => ["#op:op_deref"] ++ collectDirectCallStemsExpr sym localTys locNms allFlds p
  | .arrow p _ =>
    ["#op:op_deref", "#op:op_arrow"] ++ collectDirectCallStemsExpr sym localTys locNms allFlds p
  | .dot b _ => collectDirectCallStemsLVal sym localTys locNms allFlds b
  | lv => AstMap.foldLValExprs
      (fun acc e => acc ++ collectDirectCallStemsExpr sym localTys locNms allFlds e) [] lv

/-- Collect direct, operator (`#op:*`), and indirect/callable (`#indirect`) call stems in `s`. -/
partial def collectDirectCallStemsStmt (sym : SymbolTable)
    (localTys : Std.HashMap String QualType) (locNms allFlds : Std.HashSet String)
    (s : CppStmt) : List String :=
  let own : List String := match s with
    | .decl ty _ (.expr _) =>
      let boolTok := if ty.ty == .bool then ["#op:op_bool"] else []
      let tags := clsTagsOfQualPrep sym ty
      let clsTok :=
        if ty.isAnyRef then tags.map fun c => s!"#dtor:{c}"
        else tags.flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
      boolTok ++ clsTok
    | .autoDecl ty _ initE =>
      if ty.isPtr then []
      else match deduceSimpleAutoTy? sym localTys ty initE with
        | some dt =>
          if isSimpleScalarQualPrep sym dt then
            if dt.stripRef.ty == .bool then ["#op:op_bool"] else []
          else
            let tags := clsTagsOfQualPrep sym dt
            if tags.isEmpty then ["#any_ctor", "#any_dtor"]
            else tags.flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
        | none => ["#any_ctor", "#any_dtor"]
    | .structBindDecl _ _ _ initE =>
      match inferSimpleExprTy? sym localTys initE with
      | some dt =>
        if isSimpleScalarQualPrep sym dt then []
        else
          let tags := clsTagsOfQualPrep sym dt
          if tags.isEmpty then ["#any_ctor", "#any_dtor"]
          else tags.flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
      | none => ["#any_ctor", "#any_dtor"]
    | .decl ty _ .zeroInit | .decl ty _ (.ctorArgs _) | .ctorDecl ty _ _ =>
      (clsTagsOfQualPrep sym ty).flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
    | .rangeFor ty _ _ _ =>
      if ty.hasAuto then ["#any_ctor", "#any_dtor"]
      else (clsTagsOfQualPrep sym ty).flatMap fun c => [s!"#ctor:{c}", s!"#dtor:{c}"]
    | .ifStmt _ _ _ | .whileStmt _ _ | .doWhileStmt _ _ | .forStmt _ (some _) _ _
    | .assumeStmt _ | .checkStmt _ _ | .assertStmt _ _ => ["#op:op_bool"]
    | .assign _ _ _ => ["#op:op_assign"]
    | .callStmt _ fn _ _ =>
      let rawTok := match fn.getLast? with | some r => [s!"#raw:{r}"] | none => []
      let indTok := match fn with
        | [nm] => if locNms.contains nm then ["#op:op_call", "#indirect"] else []
        | _ => []
      [manglePath fn] ++ rawTok ++ indTok
    | _ => []
  AstMap.foldStmtChildren
    (fun acc e => acc ++ collectDirectCallStemsExpr sym localTys locNms allFlds e)
    (fun acc lv => acc ++ collectDirectCallStemsLVal sym localTys locNms allFlds lv)
    (fun acc st => acc ++ collectDirectCallStemsStmt sym localTys locNms allFlds st) own s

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

private partial def stmtTakesAddrIn (sym : SymbolTable) (localTys : Std.HashMap String QualType)
    (state : Std.HashSet String × List (String × String))
    (s : CppStmt) : Std.HashSet String × List (String × String) :=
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
          | some ci =>
            ci.ctors.foldl (fun a ctor =>
              markRefCallArgs sym includeFnRef false (QualType.plain .void) a
                ctor.params args) accF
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

private partial def escapeRootVarsOfLValExpr : CppExpr → List String
  | .var nm => [nm]
  | .field b _ | .index b _ | .cast _ b | .staticCast _ b
  | .reinterpretCast _ b | .stdMove b => escapeRootVarsOfLValExpr b
  | .ternary _ t f => escapeRootVarsOfLValExpr t ++ escapeRootVarsOfLValExpr f
  | _ => []

private partial def collectEscapeAddrTakenExpr (acc : Std.HashSet String) (e : CppExpr) :
    Std.HashSet String :=
  match e with
  | .sizeofExpr _ => acc
  | _ =>
    let acc1 := match e with
      | .unary .addrOf sub => (escapeRootVarsOfLValExpr sub).foldl Std.HashSet.insert acc
      | _ => acc
    AstMap.foldExprChildren collectEscapeAddrTakenExpr acc1 e

private partial def collectEscapeAddrTakenStmt (acc : Std.HashSet String) (s : CppStmt) :
    Std.HashSet String :=
  let acc1 := match s with
    | .decl ty _ (.expr e) | .autoDecl ty _ e =>
      if ty.isAnyRef then (escapeRootVarsOfLValExpr e).foldl Std.HashSet.insert acc else acc
    | _ => acc
  AstMap.foldStmtChildren collectEscapeAddrTakenExpr
    (fun a lv => AstMap.foldLValExprs collectEscapeAddrTakenExpr a lv)
    collectEscapeAddrTakenStmt acc1 s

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
      if (manglePath fn |>.splitOn "__ctor").length > 1 then
        args.any (exprMayCarryNonLocalPtr ctx)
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
      if (manglePath fn |>.splitOn "__ctor").length > 1 then
        let ptrAs := args.filter fun a =>
          (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a
        match ptrAs with
        | [] => 0
        | a0 :: rest =>
          rest.foldl (fun m a => Nat.min m (exprTargetMinDepth ctx a)) (exprTargetMinDepth ctx a0)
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
      match arr with
      | .var nm =>
        if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
          ctx.localDepth.getD nm 0
        else exprTargetMinDepth ctx arr
      | .field b fld =>
        if fldIsInlineArrInSym ctx.sym fld then lvalTargetMinDepth ctx b
        else exprTargetMinDepth ctx arr
      | _ => exprTargetMinDepth ctx arr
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
      match arr with
      | .var nm =>
        if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
          (ctx.pointsTo.getD nm {},
            ctx.pointsToUnknown.contains nm || ctx.nonLocalPtrs.contains nm)
        else derefPointsTo ctx arr
      | .field b fld =>
        if fldIsInlineArrInSym ctx.sym fld then exprPointsTo ctx b
        else derefPointsTo ctx arr
      | _ => derefPointsTo ctx arr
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
      if (manglePath fn |>.splitOn "__ctor").length > 1 then
        let ptrAs := args.filter fun a =>
          (exprStackDepth ctx a).isSome || exprMayCarryNonLocalPtr ctx a
        ptrAs.foldl (fun (acc, u) a =>
          let (ps, ua) := exprPointsTo ctx a
          (unionSet acc ps, u || ua)) ({}, false)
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
      match arr with
      | .var nm =>
        if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
          (({} : Std.HashSet String).insert nm, false)
        else exprPointsTo ctx arr
      | .field b fld =>
        if fldIsInlineArrInSym ctx.sym fld then lvalPointsTo ctx b
        else exprPointsTo ctx arr
      | _ => exprPointsTo ctx arr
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
      match arr with
      | .var nm =>
        if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
          ctx.localDepth.get? nm
        else ctx.taintedDepth.get? nm
      | .field b fld =>
        if fldIsInlineArrInSym ctx.sym fld then
          maxOpt (lvalExprStackDepth ctx b) (exprStackDepth ctx arr)
        else exprStackDepth ctx arr
      | .index _ _ => maxOpt (lvalExprStackDepth ctx arr) (exprStackDepth ctx arr)
      | _ => exprStackDepth ctx arr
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
    | .unary .deref p | .arrow p _ => derefValueStackDepth ctx p
    | .unary .lognot _ => none
    | .unary _ sub => exprStackDepth ctx sub
    | .field b fld =>
      if fldIsCArrayInSym ctx.sym fld then
        maxOpt (lvalExprStackDepth ctx b) (exprStackDepth ctx b)
      else exprStackDepth ctx b
    | .index arr _ =>
      match arr with
      | .var nm =>
        if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
          ctx.taintedDepth.get? nm
        else derefValueStackDepth ctx arr
      | .field b fld =>
        if fldIsInlineArrInSym ctx.sym fld then exprStackDepth ctx b
        else derefValueStackDepth ctx arr
      | _ => derefValueStackDepth ctx arr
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
      if tyCanCarryPtrOrAddr ctx.sym ty then foldMaxOpt (args.map (exprStackDepth ctx))
      else none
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
      else if (fnNm.splitOn "__ctor").length > 1 then
        let clsNm := (fnNm.splitOn "__ctor").headD ""
        let canHold :=
          if clsNm.isEmpty then true
          else if clsNm.startsWith fnRefClsPrefix then true
          else match ctx.sym.classes.get? clsNm with
            | some _ => tyCanCarryPtrOrAddr ctx.sym (QualType.plain (.structTag [clsNm] false))
            | none => true
        if canHold then foldMaxOpt (args.map (exprStackDepth ctx)) else none
      else if let some cs := lookupSummaryForCall? ctx.sym ctx.fnEffs fn then
        let fi? := ctx.sym.fnByMangled.get? fnNm
        let dDirect := cs.paramToRet.map fun idx =>
          match args[idx]? with
          | some a =>
            let isRefP := (fi?.bind (·.params[idx]?)).map (·.ty.isAnyRef) == some true
            if isRefP then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
            else exprStackDepth ctx a
          | none => none
        let dDeref := cs.paramDerefToRet.map fun idx =>
          let isRefP := (fi?.bind (·.params[idx]?)).map (·.ty.isAnyRef) == some true
          match args[idx]? with
          | some a =>
            if isRefP then exprStackDepth ctx a
            else match a with
              | .unary .addrOf sub => exprStackDepth ctx sub
              | _ => derefValueStackDepth ctx a
          | none => none
        foldMaxOpt (dDirect ++ dDeref)
      else match ctx.sym.fnByMangled.get? fnNm with
        | some fi =>
          if tyCanCarryPtrOrAddr ctx.sym fi.retTy then
            foldMaxOpt ((fi.params.zip args).map fun (p, a) =>
              if p.ty.isRef then maxOpt (lvalExprStackDepth ctx a) (exprStackDepth ctx a)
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

private partial def classifyLValStore (ctx : EscapeCtx) (lv : CppLVal)
    (isPartial : Bool := false) : StoreTargetKind :=
  match lv with
  | .var nm =>
    if ctx.paramRefs.contains nm then .nonLocalVar
    else if ctx.localRefs.contains nm then .localRef nm
    else if ctx.localDepth.contains nm then .directLocal nm isPartial
    else .nonLocalVar
  | .deref p | .arrow p _ | .exprDot p _ => .indirectPtr p
  | .index arr _ =>
    match arr with
    | .var nm =>
      if ctx.localArrays.contains nm || ctx.localInplaceVecs.contains nm then
        .directLocal nm true
      else .indirectPtr arr
    | .field b fld =>
      if fldIsInlineArrInSym ctx.sym fld then
        match rootVarOfFieldChain? b with
        | some nm =>
          if ctx.localRefs.contains nm then .localRef nm
          else if ctx.localDepth.contains nm then .directLocal nm true
          else .indirectPtr arr
        | none => .indirectPtr arr
      else .indirectPtr arr
    | _ => .indirectPtr arr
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
      if hasUnk || tgts.isEmpty then maxOpt ctx.anyDerefStackStore (some dSrc)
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
    let hop2 := cur.pointsTo.getD p1 {}
    cur := updateTargetPtrs cur hop2 (cur.pointsToUnknown.contains p1) (some dSrc) rhsNonLoc
      none ({}, false)
  return cur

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
    let (h1, _) := if isRefAt idx then lvalPointsTo c a else exprPointsTo c a
    let h2 := foldMaxOpt (h1.toList.map fun p =>
      foldMaxOpt ((c.pointsTo.getD p {}).toList.map fun q => c.taintedDepth.get? q))
    maxOpt base h2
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
        if (argDirectDepth cur si sArg).isSome then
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
        | .ctorArgs args =>
          if canHold then
            (ctorPtrArgs args).foldl (fun (ps, u) a =>
              let (ps2, u2) := exprPointsTo cur a
              (unionSet ps ps2, u || u2)) ({}, false)
          else ({}, false)
        | _ => ({}, false)
      let isNonLoc := canHold && match init with
        | .expr e => exprMayCarryNonLocalPtr cur e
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
        if fnNm.endsWith "__mem" && (fnNm.splitOn "__ctor").length > 1 then
          if let thisArg :: realArgs := args then
            if let some dSrc := foldMaxOpt (realArgs.map (exprStackDepth cur)) then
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
            taintedDepth := match td with
              | some d => cur.taintedDepth.insert nm d
              | none => cur.taintedDepth.erase nm
            refAddrDepth := cur.refAddrDepth.erase nm
            targetMinDepth := cur.targetMinDepth.erase nm
            pointsTo := cur.pointsTo.erase nm
            pointsToUnknown :=
              if canHold then cur.pointsToUnknown.insert nm else cur.pointsToUnknown.erase nm
            declaredInScope := cur.declaredInScope.insert nm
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
  let addrTaken := body.foldl collectEscapeAddrTakenStmt {}
  let ctx0 : EscapeCtx := {
    sym, fnEffs, curDepth := 1
    paramPtrs := pPtrs, paramRefs := pRefs, nonLocalPtrs := nlPtrs, localDepth := locD
    addrTakenLocals := addrTaken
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
