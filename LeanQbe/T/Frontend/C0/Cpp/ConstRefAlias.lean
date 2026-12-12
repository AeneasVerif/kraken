/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Reference ABI Classification & Whole-TU Alias/Reinterpret Analysis (`Cpp.ConstRefAlias`)

Extracted from `ConstRef.lean` to keep module sizes well below limits:
* `RefAbi`, `refAbiOf`, `isConstTableExpr`, `localConstRefIsMemBacked`
* `typesMayAlias`, `writableCapsOfQual`, `methodUsesMemThis`,
  `fnParamRefAbiForSig`, `fnParamRefAbiAt`
* `populateAliasReinterpretInfo` (Pass 2.5 whole-TU alias/reinterpret/extern-escape propagation)
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Two-Tier Reference ABI Classification -/

/-- Lowered C0 ABI for a C++0 reference type (`T &` or `const T &`). -/
inductive RefAbi : Type
  | valueReg
  | memPtr
  deriving Repr, BEq, Inhabited

/-- Determine the exact C0 ABI of a reference to `inner`:
* Mutable `T &` and any reference return ALWAYS use `.memPtr` (`T *`).
* `const T &` parameters/locals use `.valueReg` (1 register, zero memory loads) for scalars
  and `≤ 8B` structs/classes, and `.memPtr` (`const T *`) for `> 8B` structs/classes. -/
def refAbiOf (sym : SymbolTable) (isConst : Bool) (isReturn : Bool) (inner : CppType) : RefAbi :=
  if isReturn || !isConst then .memPtr
  else
    match inner with
    | .bool | .int _ _ | .f64 | .ptr _ | .enumTag _ _ => .valueReg
    | .structTag [nm] _ | .named [nm] _ =>
      match sym.classes.get? nm with
      | some ci =>
        if !ci.isUnion && !ci.isPolymorphic && (ci.kind matches .regHandle _) then
          .valueReg
        else .memPtr
      | none => .memPtr
    | _ => .memPtr

/-- Return `true` if `e` indexes/references an immutable C0 constant table (`sym.constTables`). -/
partial def isConstTableExpr (sym : SymbolTable) : CppExpr → Bool
  | .var canon => sym.constTables.contains canon
  | .index arr _ => isConstTableExpr sym arr
  | .ternary _ t f => isConstTableExpr sym t || isConstTableExpr sym f
  | _ => false

/-- Determine whether a local `const T &` initialized from `expr` (`isMemBacked`)
should use `.memPtr` (`true`) or register/frozen alias (`false`). -/
def localConstRefIsMemBacked (sym : SymbolTable) (e : CppExpr) (isMemBacked : Bool) : Bool :=
  isMemBacked && !isConstTableExpr sym e

/-- Determine whether a `.regHandle` `const` method requires pointer `this` (`.memThis`)
due to aliasing writable capabilities, returning a reference, or mutable pointer casts. -/
def methodUsesMemThis (sym : SymbolTable) (ci : ClassInfo) (mi : MethodInfo) : Bool :=
  if !mi.isConst then true
  else match ci.kind with
    | .regHandle _ =>
      let clsTy := CppType.structTag [ci.canonName] false
      let retAlias := mi.retTy.isRef && typesMayAlias sym clsTy mi.retTy.stripRef.ty
      let paramAlias := mi.params.any fun p =>
        (writableCapsOfQual sym p.ty).any (typesMayAlias sym clsTy)
      let clsFieldAlias :=
        !mi.isStatic &&
          (writableCapsOfQual sym (QualType.plain clsTy)).any (typesMayAlias sym clsTy)
      retAlias || paramAlias || clsFieldAlias || mi.hasMutableReinterpret
    | _ => true

/-- Alias-aware `RefAbi` calculation for parameter `paramIdx` of a signature
`(hasMutReinterp, retTy, params)` when `inner` is the referenced type. -/
def fnParamRefAbiForSig (sym : SymbolTable) (hasMutReinterp : Bool) (retTy : QualType)
    (params : List ParamDecl) (paramIdx : Nat) (inner : QualType) : RefAbi :=
  if !inner.isConst then .memPtr
  else if refAbiOf sym true false inner.ty == .memPtr then .memPtr
  else if hasMutReinterp then .memPtr
  else if retTy.isRef && typesMayAlias sym inner.ty retTy.stripRef.ty then .memPtr
  else
    let indexed := (List.range params.length).zip params
    let hasWriter := indexed.any fun (j, pj) =>
      j != paramIdx && (writableCapsOfQual sym pj.ty).any (typesMayAlias sym inner.ty)
    if hasWriter then .memPtr else .valueReg

/-- Alias-aware `RefAbi` lookup for parameter `paramIdx` of mangled function `fnName`. -/
def fnParamRefAbiAt (sym : SymbolTable) (fnName : String) (paramIdx : Nat)
    (inner : QualType) : RefAbi :=
  if !inner.isConst then .memPtr
  else if refAbiOf sym true false inner.ty == .memPtr then .memPtr
  else match sym.fnByMangled.get? fnName with
    | some fi => fnParamRefAbiForSig sym fi.hasMutableReinterpret fi.retTy fi.params paramIdx inner
    | none => .valueReg

/-! ## Pass 2.5: Whole-TU Alias / Reinterpret / Extern-Escape Analysis -/

private def mergeEdges (m : Std.HashMap String (List String)) (k : String)
    (cs : List String) : Std.HashMap String (List String) :=
  m.insert k (m.getD k [] ++ cs)

private def isKnownPureRuntimeExtern (nm : String) : Bool :=
  nm == "c0_abort" || nm.startsWith "c0_page_" ||
  nm.startsWith "c0_slab_" || nm.startsWith "c0_buddy_" ||
  nm.startsWith "c0_f64_" ||
  nm == "c0_malloc" || nm == "c0_calloc" || nm == "c0_realloc" || nm == "c0_free" ||
  nm == "bssl_crypto_memcmp"

private def isSynthBoringAllocHelper (clsNm methNm : String) : Bool :=
  (clsNm.startsWith "bssl_UniquePtr_" || clsNm.startsWith "bssl_Array_" ||
    clsNm.startsWith "bssl_InplaceVector_") &&
  (methNm == "__alloc_zero" || methNm == "__alloc_raw" || methNm == "__alloc_val")

private def shortClsName (nm : String) : String :=
  (nm.splitOn "__").getLastD nm

private def clsNamePair (nm : String) : List String :=
  let s := shortClsName nm
  if s == nm then [nm] else [nm, s]

private partial def subobjClassTags (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 12) : List String :=
  if fuel == 0 then []
  else match qt.ty with
  | .array elem _ | .arrayExpr elem _ | .optional elem | .uniquePtr elem
  | .boringArray elem | .inplaceVector elem _ | .inplaceVectorExpr elem _ =>
    subobjClassTags sym elem (fuel - 1)
  | .expected ok err =>
    subobjClassTags sym ok (fuel - 1) ++ subobjClassTags sym err (fuel - 1)
  | .tuple elems =>
    elems.flatMap (subobjClassTags sym · (fuel - 1))
  | .anonAggregate _ flds =>
    flds.flatMap fun f => subobjClassTags sym f.ty (fuel - 1)
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let nm := manglePath p
    if sym.classes.contains nm then clsNamePair nm
    else
      let direct := match sym.typedefs.get? nm with
        | some target => subobjClassTags sym target (fuel - 1)
        | none => []
      let byShort := match p with
        | [short] =>
          sym.typedefs.toList.flatMap fun (k, tgt) =>
            if shortClsName k == short then subobjClassTags sym tgt (fuel - 1) else []
        | _ => []
      if direct.isEmpty && byShort.isEmpty then clsNamePair nm
      else dedupStr (clsNamePair nm ++ direct ++ byShort)
  | _ => []

private def classFieldTysInHierarchy (sym : SymbolTable) (clsCanon : String) :
    Std.HashMap String QualType :=
  match sym.classes.get? clsCanon with
  | none => {}
  | some ci =>
    (clsCanon :: ci.ancestors).foldl (fun acc anc =>
      match sym.classes.get? anc with
      | some aci =>
        aci.fields.foldl (fun a f => if f.name == "__base" then a else a.insert f.name f.ty) acc
      | none => acc) {}

private def classSubobjTags (sym : SymbolTable) (cd : ClassDecl) (ci : ClassInfo) : List String :=
  let baseNames :=
    ci.ancestors ++ ci.baseClass.toList ++ cd.bases.map (fun b => manglePath b.basePath)
  let baseTags := baseNames.flatMap clsNamePair
  let ciFieldTags := ci.fields.flatMap fun fi =>
    if fi.name == "__base" then [] else subobjClassTags sym fi.ty
  let cdFieldTags := cd.fields.flatMap fun fi =>
    if fi.name == some "__base" then [] else subobjClassTags sym fi.ty
  baseTags ++ ciFieldTags ++ cdFieldTags

private def scanParamDefaults (sym : SymbolTable) (seedTys : Std.HashMap String QualType)
    (locNms allFlds : Std.HashSet String) (params : List ParamDecl) : Bool × List String :=
  params.foldl (fun (dirty, calls) p =>
    match p.defaultVal with
    | some defE =>
      (dirty || exprHasMutablePtrCast sym defE,
       calls ++ collectDirectCallStemsExpr sym seedTys locNms allFlds defE)
    | none => (dirty, calls)) (false, [])

private structure DefinedCallables : Type where
  fns : Std.HashSet String := {}
  meths : Std.HashSet String := {}
  ctors : Std.HashSet String := {}

private def collectDefinedCallables (unit : CppUnit) : DefinedCallables := Id.run do
  let mut res : DefinedCallables := {}
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if fd.body.isSome then
        res := { res with fns := res.fns.insert fd.name }
    | .classDecl cd =>
      for md in cd.methods do
        if md.body.isSome then
          let k := s!"{cd.name}::{md.name}:{md.isConst}:{md.isStatic}:{md.params.length}"
          res := { res with meths := res.meths.insert k }
      for c in cd.ctors do
        if c.body.isSome then
          let k := s!"{cd.name}:{c.params.length}"
          res := { res with ctors := res.ctors.insert k }
    | _ => pure ()
  return res

private def opKindOfFn? (sym : SymbolTable) (fnNm : String) : Option String :=
  match (sym.fnByMangled.get? fnNm).bind fun fi =>
      if fi.rawName.startsWith "op_" then some fi.rawName else none with
  | some k => some k
  | none =>
    let parts := fnNm.splitOn "__op_"
    if parts.length > 1 then
      let rest := (parts.drop 1).headD ""
      some ("op_" ++ ((rest.splitOn "__").headD rest))
    else none

private def recordDirtyFnRaw (sym : SymbolTable) (fnNm : String)
    (raws : Std.HashSet String) : Std.HashSet String :=
  let r1 := match sym.fnByMangled.get? fnNm with
    | some fi => raws.insert fi.rawName |>.insert fi.stem
    | none => raws
  let r2 := match (fnNm.splitOn "__").getLast? with
    | some tail => r1.insert tail
    | none => r1
  r2.insert fnNm

private def baseHelperStem (nm : String) : String :=
  if nm.endsWith "__cval" || nm.endsWith "__sroa" then (nm.dropEnd 6).toString
  else if nm.endsWith "__val" || nm.endsWith "__mem" then (nm.dropEnd 5).toString
  else nm

private structure AliasScanState : Type where
  directFns : Std.HashSet String := {}
  fnEdges : Std.HashMap String (List String) := {}
  methodDirect : Std.HashSet String := {}
  bareThisMeths : Std.HashSet String := {}
  bodylessCallees : Std.HashSet String := {}
  dirtyRawNames : Std.HashSet String := {}
  dirtyMethNames : Std.HashSet String := {}
  dirtyCtors : Std.HashSet String := {}
  dirtyDtors : Std.HashSet String := {}
  deletedMeths : Std.HashSet String := {}
  opEdges : List (String × List String) := []
  dirtyOpKinds : Std.HashSet String := {}
  dirtyFnPtrTargets : Std.HashSet String := {}

private def scanClassDeclAlias (sym : SymbolTable) (allFlds : Std.HashSet String)
    (defined : DefinedCallables) (cd : ClassDecl) (st0 : AliasScanState) : AliasScanState :=
  Id.run do
  let mut st := st0
  let shortCls := shortClsName cd.name
  let encFlds := (classFieldNamesInHierarchy sym cd.name).toList
  let encFldSet : Std.HashSet String := encFlds.foldl Std.HashSet.insert {}
  let encFldTys := classFieldTysInHierarchy sym cd.name
  let some ci := sym.classes.get? cd.name | return st
  let subTags := classSubobjTags sym cd ci
  let subobjDtorCalls := subTags.map fun c => s!"#dtor:{c}"
  let subobjCtorCalls := subTags.map fun c => s!"#ctor:{c}"
  let fieldDefDirty := cd.fieldDefaults.any fun (_, e) => exprHasMutablePtrCast sym e
  let fieldDefCalls := cd.fieldDefaults.flatMap fun (_, e) =>
    collectDirectCallStemsExpr sym encFldTys encFldSet allFlds e
  let synthCtorEdges := fieldDefCalls ++ subobjCtorCalls
  if fieldDefDirty then
    st := { st with dirtyCtors := st.dirtyCtors.insert cd.name |>.insert shortCls }
    for ciCtor in ci.ctors do
      st := { st with directFns := st.directFns.insert ciCtor.mangledName }
  if !synthCtorEdges.isEmpty then
    st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__ctor_synth" synthCtorEdges }
  if !subobjDtorCalls.isEmpty then
    st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__dtor" subobjDtorCalls }
  if ci.isPolymorphic then
    for anc in ci.ancestors do
      if (sym.classes.get? anc).any (·.isPolymorphic) then
        st := { st with
          fnEdges := mergeEdges st.fnEdges s!"{anc}::__dtor" [s!"#dtor:{cd.name}"]
        }
  for md in cd.methods do
    if md.isDeleted then
      if let some ms := ci.methods.get? md.name then
        for mi in ms do
          if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
              paramDeclsMatchPrep mi.params md.params then
            st := { st with deletedMeths := st.deletedMeths.insert mi.mangledName }
    let (defDirty, defCalls) := scanParamDefaults sym encFldTys encFldSet allFlds md.params
    match md.body with
    | some body =>
      let hasMutCast := defDirty || body.any (stmtHasMutablePtrCast sym)
      let hasBareThis := body.any stmtHasBareThisEscape
      if hasMutCast then
        let dops :=
          if md.name == "__op_call" then st.dirtyOpKinds.insert "op_call"
          else if md.name == "__op_bool" || md.name == "op_bool" then
            st.dirtyOpKinds.insert "op_bool"
          else st.dirtyOpKinds
        st := { st with
          dirtyMethNames := st.dirtyMethNames.insert md.name
          dirtyOpKinds := dops
        }
        if let some ms := ci.methods.get? md.name then
          for mi in ms do
            if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                mi.params.length == md.params.length then
              st := { st with
                methodDirect := st.methodDirect.insert mi.mangledName
                directFns := st.directFns.insert mi.mangledName
                dirtyFnPtrTargets :=
                  if mi.isStatic && !isSynthBoringAllocHelper cd.name md.name then
                    st.dirtyFnPtrTargets.insert mi.mangledName
                  else st.dirtyFnPtrTargets
              }
      else if hasBareThis then
        if let some ms := ci.methods.get? md.name then
          for mi in ms do
            if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                mi.params.length == md.params.length then
              st := { st with bareThisMeths := st.bareThisMeths.insert mi.mangledName }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames md.params body)
      let locTys := collectBodyLocalTys sym encFldTys md.params body
      let callees := defCalls ++ body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
      st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::{md.name}" callees }
    | none =>
      if !defCalls.isEmpty then
        st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::{md.name}" defCalls }
      let methKey := s!"{cd.name}::{md.name}:{md.isConst}:{md.isStatic}:{md.params.length}"
      let isBodylessExtern :=
        !md.isDeleted && !md.isPureVirtual && md.name != fnRefSigMethName &&
          !cd.name.startsWith fnRefClsPrefix && !defined.meths.contains methKey
      if defDirty || isBodylessExtern then
        let dops :=
          if md.name == "__op_call" then st.dirtyOpKinds.insert "op_call"
          else if md.name == "__op_bool" || md.name == "op_bool" then
            st.dirtyOpKinds.insert "op_bool"
          else st.dirtyOpKinds
        st := { st with
          dirtyMethNames := st.dirtyMethNames.insert md.name
          dirtyOpKinds := dops
        }
        if let some ms := ci.methods.get? md.name then
          for mi in ms do
            if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                mi.params.length == md.params.length then
              st := { st with
                methodDirect :=
                  if defDirty then st.methodDirect.insert mi.mangledName else st.methodDirect
                directFns :=
                  if defDirty then st.directFns.insert mi.mangledName else st.directFns
                bodylessCallees :=
                  if isBodylessExtern then st.bodylessCallees.insert mi.mangledName
                  else st.bodylessCallees
                dirtyFnPtrTargets :=
                  if mi.isStatic && !isSynthBoringAllocHelper cd.name md.name then
                    st.dirtyFnPtrTargets.insert mi.mangledName
                  else st.dirtyFnPtrTargets
              }
  for (cIdx, c) in (List.range cd.ctors.length).zip cd.ctors do
    let (defDirty, defCalls) := scanParamDefaults sym encFldTys encFldSet allFlds c.params
    match c.body with
    | some body =>
      let initDirty :=
        defDirty || fieldDefDirty ||
          c.inits.any fun mi => mi.args.any (exprHasMutablePtrCast sym)
      let bodyDirty := body.any (stmtHasMutablePtrCast sym)
      if initDirty || bodyDirty then
        st := { st with dirtyCtors := st.dirtyCtors.insert cd.name |>.insert shortCls }
        for ciCtor in ci.ctors do
          if ciCtor.params.length == c.params.length then
            st := { st with directFns := st.directFns.insert ciCtor.mangledName }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames c.params body)
      let locTys := collectBodyLocalTys sym encFldTys c.params body
      let initCalls :=
        c.inits.flatMap fun mi =>
          mi.args.flatMap (collectDirectCallStemsExpr sym locTys locNms allFlds)
      let bodyCalls := body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
      let allCalls := defCalls ++ synthCtorEdges ++ initCalls ++ bodyCalls
      st := { st with
        fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__ctor_{cIdx}" allCalls
      }
    | none =>
      let ctorKey := s!"{cd.name}:{c.params.length}"
      let isBodylessExtern :=
        !c.isDeleted && !c.isDefaulted && !defined.ctors.contains ctorKey &&
          !cd.name.startsWith fnRefClsPrefix
      if defDirty || fieldDefDirty || isBodylessExtern then
        st := { st with dirtyCtors := st.dirtyCtors.insert cd.name |>.insert shortCls }
        for ciCtor in ci.ctors do
          if ciCtor.params.length == c.params.length then
            if defDirty || fieldDefDirty then
              st := { st with directFns := st.directFns.insert ciCtor.mangledName }
            else
              st := { st with bodylessCallees := st.bodylessCallees.insert ciCtor.mangledName }
      let ctorEdges := defCalls ++ (if !c.isDeleted then synthCtorEdges else [])
      if !ctorEdges.isEmpty then
        st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__ctor_{cIdx}" ctorEdges }
  if let some dt := cd.dtor then
    match dt.body with
    | some body =>
      if body.any (stmtHasMutablePtrCast sym) then
        st := { st with dirtyDtors := st.dirtyDtors.insert cd.name |>.insert shortCls }
        if let some dm := ci.dtorMangledName then
          st := { st with directFns := st.directFns.insert dm }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames [] body)
      let locTys := collectBodyLocalTys sym encFldTys [] body
      let callees := body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
      st := { st with fnEdges := mergeEdges st.fnEdges s!"{cd.name}::__dtor" callees }
    | none =>
      if !dt.isDefaulted && !dt.isPureVirtual then
        st := { st with dirtyDtors := st.dirtyDtors.insert cd.name |>.insert shortCls }
        if let some dm := ci.dtorMangledName then
          st := { st with bodylessCallees := st.bodylessCallees.insert dm }
  for od in cd.operators do
    let opK := mangleOpName od.op
    let (defDirty, defCalls) := scanParamDefaults sym encFldTys encFldSet allFlds od.params
    match od.body with
    | some body =>
      if defDirty || body.any (stmtHasMutablePtrCast sym) then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames od.params body)
      let locTys := collectBodyLocalTys sym encFldTys od.params body
      let callees := defCalls ++ body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
      st := { st with opEdges := (opK, callees) :: st.opEdges }
    | none =>
      if defDirty then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
      if !defCalls.isEmpty then
        st := { st with opEdges := (opK, defCalls) :: st.opEdges }
  for aop in cd.assignOps do
    let (defDirty, defCalls) := scanParamDefaults sym encFldTys encFldSet allFlds [aop.param]
    match aop.body with
    | some body =>
      if defDirty || body.any (stmtHasMutablePtrCast sym) then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert "op_assign" }
      let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames [aop.param] body)
      let locTys := collectBodyLocalTys sym encFldTys [aop.param] body
      let callees := defCalls ++ body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
      st := { st with opEdges := ("op_assign", callees) :: st.opEdges }
    | none =>
      if defDirty then
        st := { st with dirtyOpKinds := st.dirtyOpKinds.insert "op_assign" }
      if !defCalls.isEmpty then
        st := { st with opEdges := ("op_assign", defCalls) :: st.opEdges }
  return st

private def applyAliasResultsToSym (sym : SymbolTable) (dirtyFns dirtyMeths bareThisMeths
    deletedMeths : Std.HashSet String) : SymbolTable := Id.run do
  let mut byM := sym.fnByMangled
  for (k, fi) in byM.toList do
    let baseK := baseHelperStem k
    let hasMut := fi.hasMutableReinterpret ||
      dirtyFns.contains k || dirtyFns.contains fi.stem || dirtyFns.contains baseK
    let isDel := fi.isDeleted || deletedMeths.contains k || deletedMeths.contains baseK
    if hasMut != fi.hasMutableReinterpret || isDel != fi.isDeleted then
      byM := byM.insert k { fi with hasMutableReinterpret := hasMut, isDeleted := isDel }
  let mut ovs := sym.fnOverloads
  for (stem, xs) in ovs.toList do
    let xs' := xs.map fun fi =>
      if dirtyFns.contains fi.mangledName || dirtyFns.contains stem then
        { fi with hasMutableReinterpret := true }
      else fi
    ovs := ovs.insert stem xs'
  let mut clss := sym.classes
  for (cnm, ci) in clss.toList do
    let mut meths' : Std.HashMap String (List MethodInfo) := {}
    let mut updatedCi := ci
    for (mnm, ms) in ci.methods.toList do
      let ms' := ms.map fun mi =>
        if dirtyMeths.contains mi.mangledName || bareThisMeths.contains mi.mangledName then
          { mi with hasMutableReinterpret := true }
        else mi
      meths' := meths'.insert mnm ms'
    updatedCi := { updatedCi with methods := meths' }
    for (_, ms) in meths'.toList do
      for mi in ms do
        if let some prevFi := byM.get? mi.mangledName then
          let usePtr := !mi.isStatic && methodUsesMemThis sym updatedCi mi
          let fiUpdated := {
            prevFi with
            hasMutableReinterpret := mi.hasMutableReinterpret
            hasThisParam := !mi.isStatic
            params :=
              if mi.isStatic then prevFi.params
              else
                let inner : QualType :=
                  { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
                let thisP : ParamDecl :=
                  if usePtr then { ty := QualType.plain (.ptr inner), name := some "c0_this" }
                  else { ty := inner, name := some "c0_this" }
                thisP :: mi.params
          }
          byM := byM.insert mi.mangledName fiUpdated
          if !mi.isStatic && (ci.kind matches .regHandle _) && mi.isConst && usePtr then
            let cvalNm := s!"{mi.mangledName}__cval"
            let clsTy : QualType := { ty := .structTag [ci.canonName] false, isConst := true }
            let pThis : ParamDecl := { ty := clsTy, name := some "c0_this" }
            let cvalFi : FnInfo := {
              fiUpdated with
              mangledName := cvalNm, stem := cvalNm
              params := pThis :: mi.params, isStatic := true, isInline := true
              hasThisParam := true
            }
            byM := byM.insert cvalNm cvalFi
    clss := clss.insert cnm updatedCi
  return { sym with fnByMangled := byM, fnOverloads := ovs, classes := clss }

/-- Pre-Pass 3 whole-unit scan detecting mutable pointer casts (`reinterpret_cast` / C-cast to
non-const pointer) and bodyless non-const pointer/ref externs, propagating alias-promotion flags
to `SymbolTable`. -/
def populateAliasReinterpretInfo (sym : SymbolTable) (unit : CppUnit) : SymbolTable := Id.run do
  let allFlds := allClassFieldNames sym
  let defined := collectDefinedCallables unit
  let mut st : AliasScanState := {}
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      let (defDirty, defCalls) := scanParamDefaults sym {} {} allFlds fd.params
      let opK? := opKindOfFn? sym fd.name
      match fd.body with
      | some body =>
        let locNms := collectBodyLocalNames fd.params body
        let locTys := collectBodyLocalTys sym {} fd.params body
        let callees :=
          defCalls ++ body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
        if let some opK := opK? then
          st := { st with opEdges := (opK, callees) :: st.opEdges }
        if defDirty || body.any (stmtHasMutablePtrCast sym) then
          let dops := match opK? with
            | some opK => st.dirtyOpKinds.insert opK
            | none => st.dirtyOpKinds
          let dfp :=
            if opK?.isNone then
              st.dirtyFnPtrTargets.insert fd.name
            else st.dirtyFnPtrTargets
          st := { st with
            directFns := st.directFns.insert fd.name
            dirtyRawNames := recordDirtyFnRaw sym fd.name st.dirtyRawNames
            dirtyOpKinds := dops
            dirtyFnPtrTargets := dfp
          }
        st := { st with fnEdges := mergeEdges st.fnEdges fd.name callees }
      | none =>
        if !defCalls.isEmpty then
          st := { st with fnEdges := mergeEdges st.fnEdges fd.name defCalls }
          if let some opK := opK? then
            st := { st with opEdges := (opK, defCalls) :: st.opEdges }
        let isBodylessExtern :=
          !defined.fns.contains fd.name && !fd.isDeleted && !isKnownPureRuntimeExtern fd.name
        if defDirty || isBodylessExtern then
          let dops := match opK? with
            | some opK => st.dirtyOpKinds.insert opK
            | none => st.dirtyOpKinds
          let dfp :=
            if opK?.isNone || isBodylessExtern then
              st.dirtyFnPtrTargets.insert fd.name
            else st.dirtyFnPtrTargets
          st := { st with
            directFns := if defDirty then st.directFns.insert fd.name else st.directFns
            bodylessCallees :=
              if isBodylessExtern then st.bodylessCallees.insert fd.name else st.bodylessCallees
            dirtyRawNames := recordDirtyFnRaw sym fd.name st.dirtyRawNames
            dirtyOpKinds := dops
            dirtyFnPtrTargets := dfp
          }
    | .operatorDecl od =>
      let opK := mangleOpName od.op
      let (defDirty, defCalls) := scanParamDefaults sym {} {} allFlds od.params
      match od.body with
      | some body =>
        if defDirty || body.any (stmtHasMutablePtrCast sym) then
          st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
        let locNms := collectBodyLocalNames od.params body
        let locTys := collectBodyLocalTys sym {} od.params body
        let callees :=
          defCalls ++ body.flatMap (collectDirectCallStemsStmt sym locTys locNms allFlds)
        st := { st with opEdges := (opK, callees) :: st.opEdges }
      | none =>
        if defDirty then
          st := { st with dirtyOpKinds := st.dirtyOpKinds.insert opK }
        if !defCalls.isEmpty then
          st := { st with opEdges := (opK, defCalls) :: st.opEdges }
    | .classDecl cd =>
      st := scanClassDeclAlias sym allFlds defined cd st
    | _ => pure ()
  if st.directFns.isEmpty && st.methodDirect.isEmpty && st.bareThisMeths.isEmpty &&
      st.bodylessCallees.isEmpty && st.dirtyCtors.isEmpty && st.dirtyDtors.isEmpty &&
      st.dirtyOpKinds.isEmpty && st.deletedMeths.isEmpty then
    return sym
  let mut dirtyFns := st.directFns
  let mut dirtyMeths := st.methodDirect
  let mut dirtyRawNames := st.dirtyRawNames
  let mut dirtyMethNames := st.dirtyMethNames
  let mut dirtyCtors := st.dirtyCtors
  let mut dirtyDtors := st.dirtyDtors
  let mut dirtyOpKinds := st.dirtyOpKinds
  let mut dirtyFnPtrTargets := st.dirtyFnPtrTargets
  let calleeIsDirty (df dm dr dmn dc dd dops dfp : Std.HashSet String) (c : String) : Bool :=
    if c.startsWith "#op:" then dops.contains ((c.drop 4).toString)
    else if c == "#indirect" then dops.contains "op_call" || !dfp.isEmpty
    else if c.startsWith "#raw:" then
      let raw := (c.drop 5).toString
      dr.contains raw || dmn.contains raw
    else if c.startsWith "#meth:" then dmn.contains ((c.drop 6).toString)
    else if c.startsWith "#ctor:" then dc.contains ((c.drop 6).toString)
    else if c.startsWith "#dtor:" then dd.contains ((c.drop 6).toString)
    else if c == "#any_ctor" then !dc.isEmpty
    else if c == "#any_dtor" then !dd.isEmpty
    else
      df.contains c || dm.contains c || dmn.contains c || st.bodylessCallees.contains c ||
      dr.contains c ||
      (sym.fnOverloads.getD c []).any (fun fi =>
        df.contains fi.mangledName || st.bodylessCallees.contains fi.mangledName)
  let callableCount : Nat := unit.decls.foldl (fun acc d =>
    match d with
    | .fnDecl _ | .operatorDecl _ => acc + 1
    | .classDecl cd =>
      acc + cd.methods.length + cd.ctors.length + 2 + cd.operators.length + cd.assignOps.length
    | _ => acc) 0
  let mut converged := false
  for _ in [:callableCount + 16] do
    let mut changed := false
    for (opK, es) in st.opEdges do
      if !dirtyOpKinds.contains opK && es.any (calleeIsDirty dirtyFns dirtyMeths
          dirtyRawNames dirtyMethNames dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
        dirtyOpKinds := dirtyOpKinds.insert opK
        changed := true
    for d in unit.decls do
      if let .fnDecl fd := d then
        if !dirtyFns.contains fd.name then
          let callees := st.fnEdges.getD fd.name []
          if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
              dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
            dirtyFns := dirtyFns.insert fd.name
            dirtyRawNames := recordDirtyFnRaw sym fd.name dirtyRawNames
            if let some opK := opKindOfFn? sym fd.name then
              dirtyOpKinds := dirtyOpKinds.insert opK
            else
              dirtyFnPtrTargets := dirtyFnPtrTargets.insert fd.name
            changed := true
      if let .classDecl cd := d then
        let shortCls := shortClsName cd.name
        if let some ci := sym.classes.get? cd.name then
          for md in cd.methods do
            let callees := st.fnEdges.getD s!"{cd.name}::{md.name}" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              if md.name == "__op_call" && !dirtyOpKinds.contains "op_call" then
                dirtyOpKinds := dirtyOpKinds.insert "op_call"
                changed := true
              if (md.name == "__op_bool" || md.name == "op_bool") &&
                  !dirtyOpKinds.contains "op_bool" then
                dirtyOpKinds := dirtyOpKinds.insert "op_bool"
                changed := true
              if let some ms := ci.methods.get? md.name then
                for mi in ms do
                  if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                      mi.params.length == md.params.length &&
                      !dirtyMeths.contains mi.mangledName then
                    dirtyMeths := dirtyMeths.insert mi.mangledName
                    dirtyFns := dirtyFns.insert mi.mangledName
                    dirtyMethNames := dirtyMethNames.insert md.name
                    if mi.isStatic && !isSynthBoringAllocHelper cd.name md.name then
                      dirtyFnPtrTargets := dirtyFnPtrTargets.insert mi.mangledName
                    changed := true
          let synthCtorCallees := st.fnEdges.getD s!"{cd.name}::__ctor_synth" []
          if synthCtorCallees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
              dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
            if !dirtyCtors.contains cd.name then
              dirtyCtors := dirtyCtors.insert cd.name |>.insert shortCls
              changed := true
            for ciCtor in ci.ctors do
              if !dirtyFns.contains ciCtor.mangledName then
                dirtyFns := dirtyFns.insert ciCtor.mangledName
                changed := true
          for (cIdx, c) in (List.range cd.ctors.length).zip cd.ctors do
            let callees := st.fnEdges.getD s!"{cd.name}::__ctor_{cIdx}" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              if !dirtyCtors.contains cd.name then
                dirtyCtors := dirtyCtors.insert cd.name |>.insert shortCls
                changed := true
              for ciCtor in ci.ctors do
                if ciCtor.params.length == c.params.length &&
                    !dirtyFns.contains ciCtor.mangledName then
                  dirtyFns := dirtyFns.insert ciCtor.mangledName
                  changed := true
          if !dirtyDtors.contains cd.name then
            let callees := st.fnEdges.getD s!"{cd.name}::__dtor" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              dirtyDtors := dirtyDtors.insert cd.name |>.insert shortCls
              if let some dm := ci.dtorMangledName then
                dirtyFns := dirtyFns.insert dm
              changed := true
    if !changed then
      converged := true
      break
  if !converged then
    for d in unit.decls do
      match d with
      | .fnDecl fd =>
        dirtyFns := dirtyFns.insert fd.name
      | .classDecl cd =>
        if let some ci := sym.classes.get? cd.name then
          for (_, ms) in ci.methods.toList do
            for mi in ms do
              dirtyMeths := dirtyMeths.insert mi.mangledName
              dirtyFns := dirtyFns.insert mi.mangledName
          for ciCtor in ci.ctors do
            dirtyFns := dirtyFns.insert ciCtor.mangledName
          if let some dm := ci.dtorMangledName then
            dirtyFns := dirtyFns.insert dm
      | _ => pure ()
  return applyAliasResultsToSym sym dirtyFns dirtyMeths st.bareThisMeths st.deletedMeths

end LeanQbe.T.Frontend.C0.Cpp
