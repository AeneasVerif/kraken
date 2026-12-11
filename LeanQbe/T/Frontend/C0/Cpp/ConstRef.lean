/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.StackAllocPrep
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Type Inference (`auto`), `const` Checking, `ResolveHooks` & Two-Tier `T&` Lowering

Implements Passes 3 and 6 of the C++0 compilation pipeline:
* `ResolveHooks`: clean extension record allowing PR-CPP-2 (`ClassRaii`) and PR-CPP-3
  (`OverloadStd`) to plug class member lookup, visibility, constructors, overloads,
  operators, and builtin value templates into Pass 3 with zero edits to `ConstRef.lean`.
* `checkAndResolveBodies` (Pass 3): single-pass bottom-up `auto` / `const auto` / `auto &` /
  `auto *` / `auto [a, b]` deduction, East+West `const` enforcement, `nullptr`,
  `static_cast` / `reinterpret_cast`, `enum class` strong typing, and dangling-ref lint.
* `lowerRefsAndEmitC0` (Pass 6): exact two-tier reference ABI lowering (`≤ 8B` `const T &`
  → register value; `> 8B` `const T &`, mutable `T &`, and `T &` returns → `T *`) emitting
  a pure `C0.TranslationUnit`.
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
  | _ => false

/-- Determine whether a local `const T &` initialized from `expr` (`isMemBacked`)
should use `.memPtr` (`true`) or register/frozen alias (`false`). -/
def localConstRefIsMemBacked (sym : SymbolTable) (e : CppExpr) (isMemBacked : Bool) : Bool :=
  isMemBacked && !isConstTableExpr sym e

private partial def sameScalarAlias (sym : SymbolTable) (a b : CppType) : Bool :=
  let a := match a with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with | some ei => ei.baseTy.ty | none => a
    | t => t
  let b := match b with
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with | some ei => ei.baseTy.ty | none => b
    | t => t
  if a == .void || b == .void then true
  else if a == .int false 8 || a == .int true 8 || b == .int false 8 || b == .int true 8 then
    true
  else if a == b then true
  else match a, b with
    | .int _ w1, .int _ w2 => w1 == w2
    | .ptr _, .ptr _ => true
    | _, _ => false

/-- Symmetric strict-aliasing and aggregate-subobject containment check: returns `true`
if writing to an lvalue of type `writeTy` may alias an object of type `readTy`. -/
def typesMayAlias (sym : SymbolTable) (readTy writeTy : CppType) : Bool :=
  let rec contain (depth : Nat) (haystack needle : CppType) : Bool :=
    match depth with
    | 0 => true
    | d + 1 =>
      if sameScalarAlias sym haystack needle then true
      else match haystack with
        | .array elem _ | .span elem | .optional elem
        | .boringArray elem | .inplaceVector elem _ =>
          contain d elem.ty needle
        | .tuple ts => ts.any (fun t => contain d t.ty needle)
        | .expected ok err => contain d ok.ty needle || contain d err.ty needle
        | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
          match sym.classes.get? nm with
          | some ci => ci.fields.any (fun fi => contain d fi.ty.ty needle)
          | none => false
        | _ => false
  contain 12 readTy writeTy || contain 12 writeTy readTy

/-- Collect all types writable through pointers/references reachable from parameter type `qt`. -/
def writableCapsOfQual (sym : SymbolTable) (qt : QualType) : List CppType :=
  let rec go (depth : Nat) (seen : List String) (t : QualType) : List CppType :=
    match depth with
    | 0 => [CppType.void]
    | d + 1 =>
      match t.ty with
      | .ptr inner | .ref inner | .rvalRef inner =>
        (if !inner.isConst then [inner.ty] else []) ++ go d seen inner
      | .span elem | .uniquePtr elem =>
        (if !elem.isConst then [elem.ty] else []) ++ go d seen elem
      | .boringArray elem =>
        let eff := { elem with isConst := t.isConst || elem.isConst }
        (if !eff.isConst then [elem.ty] else []) ++ go d seen eff
      | .array elem _ | .optional elem | .inplaceVector elem _ =>
        go d seen { elem with isConst := t.isConst || elem.isConst }
      | .expected ok err =>
        go d seen { ok with isConst := t.isConst || ok.isConst } ++
        go d seen { err with isConst := t.isConst || err.isConst }
      | .tuple ts =>
        ts.foldl (fun acc x => acc ++ go d seen { x with isConst := t.isConst || x.isConst }) []
      | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
        if seen.contains nm then []
        else match sym.classes.get? nm with
          | some ci =>
            ci.fields.foldl (fun acc fi =>
              acc ++ go d (nm :: seen) { fi.ty with isConst := t.isConst || fi.ty.isConst }) []
          | none => []
      | _ => []
  go 10 [] qt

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

/-- Pre-Pass 3 whole-unit scan detecting mutable pointer casts (`reinterpret_cast` / C-cast to
non-const pointer) and propagating alias-promotion flags to `SymbolTable`. -/
def populateAliasReinterpretInfo (sym : SymbolTable) (unit : CppUnit) : SymbolTable := Id.run do
  let allFlds := allClassFieldNames sym
  let mut directFns : Std.HashSet String := {}
  let mut fnEdges : Std.HashMap String (List String) := {}
  let mut methodDirect : Std.HashSet String := {}
  let mut bareThisMeths : Std.HashSet String := {}
  let mut dirtyRawNames : Std.HashSet String := {}
  let mut dirtyMethNames : Std.HashSet String := {}
  let mut dirtyCtors : Std.HashSet String := {}
  let mut dirtyDtors : Std.HashSet String := {}
  let mut deletedMeths : Std.HashSet String := {}
  let mut opEdges : List (String × List String) := []
  let mut dirtyOpKinds : Std.HashSet String := {}
  let mut dirtyFnPtrTargets : Std.HashSet String := {}
  let opKindOfFn? (fnNm : String) : Option String :=
    match (sym.fnByMangled.get? fnNm).bind fun fi =>
        if fi.rawName.startsWith "op_" then some fi.rawName else none with
    | some k => some k
    | none =>
      let parts := fnNm.splitOn "__op_"
      if parts.length > 1 then
        let rest := (parts.drop 1).headD ""
        some ("op_" ++ ((rest.splitOn "__").headD rest))
      else none
  let recordDirtyFnRaw (fnNm : String) (raws : Std.HashSet String) : Std.HashSet String :=
    let r1 := match sym.fnByMangled.get? fnNm with
      | some fi => raws.insert fi.rawName |>.insert fi.stem
      | none => raws
    let r2 := match (fnNm.splitOn "__").getLast? with
      | some tail => r1.insert tail
      | none => r1
    r2.insert fnNm
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if let some body := fd.body then
        let locNms := collectBodyLocalNames fd.params body
        let callees := body.flatMap (collectDirectCallStemsStmt locNms allFlds)
        let opK? := opKindOfFn? fd.name
        if let some opK := opK? then
          opEdges := (opK, callees) :: opEdges
        if body.any stmtHasMutablePtrCast then
          directFns := directFns.insert fd.name
          dirtyRawNames := recordDirtyFnRaw fd.name dirtyRawNames
          if let some opK := opK? then
            dirtyOpKinds := dirtyOpKinds.insert opK
          else if !fd.name.startsWith "bssl_" then
            dirtyFnPtrTargets := dirtyFnPtrTargets.insert fd.name
        fnEdges := fnEdges.insert fd.name callees
    | .operatorDecl od =>
      if let some body := od.body then
        let opK := mangleOpName od.op
        if body.any stmtHasMutablePtrCast then
          dirtyOpKinds := dirtyOpKinds.insert opK
        let locNms := collectBodyLocalNames od.params body
        opEdges := (opK, body.flatMap (collectDirectCallStemsStmt locNms allFlds)) :: opEdges
    | .classDecl cd =>
      let shortCls := (cd.name.splitOn "__").getLastD cd.name
      let encFlds := (classFieldNamesInHierarchy sym cd.name).toList
      if let some ci := sym.classes.get? cd.name then
        for md in cd.methods do
          if md.isDeleted then
            if let some ms := ci.methods.get? md.name then
              for mi in ms do
                if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                    paramDeclsMatchPrep mi.params md.params then
                  deletedMeths := deletedMeths.insert mi.mangledName
          if let some body := md.body then
            let hasMutCast := body.any stmtHasMutablePtrCast
            let hasBareThis := body.any stmtHasBareThisEscape
            if hasMutCast then
              dirtyMethNames := dirtyMethNames.insert md.name
              if md.name == "__op_call" then dirtyOpKinds := dirtyOpKinds.insert "op_call"
              if let some ms := ci.methods.get? md.name then
                for mi in ms do
                  if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                      mi.params.length == md.params.length then
                    methodDirect := methodDirect.insert mi.mangledName
                    directFns := directFns.insert mi.mangledName
                    if mi.isStatic && !cd.name.startsWith "bssl_" then
                      dirtyFnPtrTargets := dirtyFnPtrTargets.insert mi.mangledName
            else if hasBareThis then
              if let some ms := ci.methods.get? md.name then
                for mi in ms do
                  if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                      mi.params.length == md.params.length then
                    bareThisMeths := bareThisMeths.insert mi.mangledName
            let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames md.params body)
            fnEdges := fnEdges.insert s!"{cd.name}::{md.name}"
              (body.flatMap (collectDirectCallStemsStmt locNms allFlds))
        for (cIdx, c) in (List.range cd.ctors.length).zip cd.ctors do
          let initDirty := c.inits.any fun mi => mi.args.any exprHasMutablePtrCast
          let bodyDirty := (c.body.getD []).any stmtHasMutablePtrCast
          if initDirty || bodyDirty then
            dirtyCtors := dirtyCtors.insert cd.name |>.insert shortCls
            for ciCtor in ci.ctors do
              if ciCtor.params.length == c.params.length then
                directFns := directFns.insert ciCtor.mangledName
          let locNms :=
            encFlds.foldl Std.HashSet.insert (collectBodyLocalNames c.params (c.body.getD []))
          let initCalls :=
            c.inits.flatMap fun mi => mi.args.flatMap (collectDirectCallStemsExpr locNms allFlds)
          let bodyCalls := (c.body.getD []).flatMap (collectDirectCallStemsStmt locNms allFlds)
          fnEdges := fnEdges.insert s!"{cd.name}::__ctor_{cIdx}" (initCalls ++ bodyCalls)
        if let some dt := cd.dtor then
          if let some body := dt.body then
            if body.any stmtHasMutablePtrCast then
              dirtyDtors := dirtyDtors.insert cd.name |>.insert shortCls
              if let some dm := ci.dtorMangledName then
                directFns := directFns.insert dm
            let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames [] body)
            fnEdges := fnEdges.insert s!"{cd.name}::__dtor"
              (body.flatMap (collectDirectCallStemsStmt locNms allFlds))
        for od in cd.operators do
          if let some body := od.body then
            let opK := mangleOpName od.op
            if body.any stmtHasMutablePtrCast then
              dirtyOpKinds := dirtyOpKinds.insert opK
            let locNms := encFlds.foldl Std.HashSet.insert (collectBodyLocalNames od.params body)
            opEdges := (opK, body.flatMap (collectDirectCallStemsStmt locNms allFlds)) :: opEdges
        for aop in cd.assignOps do
          if let some body := aop.body then
            if body.any stmtHasMutablePtrCast then
              dirtyOpKinds := dirtyOpKinds.insert "op_assign"
            let locNms :=
              encFlds.foldl Std.HashSet.insert (collectBodyLocalNames [aop.param] body)
            opEdges := ("op_assign", body.flatMap (collectDirectCallStemsStmt locNms allFlds)) ::
              opEdges
    | _ => pure ()
  if directFns.isEmpty && methodDirect.isEmpty && bareThisMeths.isEmpty && dirtyCtors.isEmpty &&
      dirtyDtors.isEmpty && dirtyOpKinds.isEmpty && deletedMeths.isEmpty then
    return sym
  let mut dirtyFns := directFns
  let mut dirtyMeths := methodDirect
  let calleeIsDirty (df : Std.HashSet String) (dm : Std.HashSet String)
      (dr : Std.HashSet String) (dmn : Std.HashSet String)
      (dc : Std.HashSet String) (dd : Std.HashSet String)
      (dops : Std.HashSet String) (dfp : Std.HashSet String) (c : String) : Bool :=
    if c.startsWith "#op:" then dops.contains ((c.drop 4).toString)
    else if c == "#indirect" then dops.contains "op_call" || !dfp.isEmpty
    else if c.startsWith "#raw:" then dr.contains ((c.drop 5).toString)
    else if c.startsWith "#meth:" then dmn.contains ((c.drop 6).toString)
    else if c.startsWith "#ctor:" then dc.contains ((c.drop 6).toString)
    else if c.startsWith "#dtor:" then dd.contains ((c.drop 6).toString)
    else
      df.contains c || dm.contains c || dr.contains c ||
      (sym.fnOverloads.getD c []).any (fun fi => df.contains fi.mangledName)
  for _ in [:unit.decls.length + 16] do
    let mut changed := false
    for (opK, es) in opEdges do
      if !dirtyOpKinds.contains opK && es.any (calleeIsDirty dirtyFns dirtyMeths
          dirtyRawNames dirtyMethNames dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
        dirtyOpKinds := dirtyOpKinds.insert opK
        changed := true
    for d in unit.decls do
      if let .fnDecl fd := d then
        if !dirtyFns.contains fd.name then
          let callees := fnEdges.getD fd.name []
          if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
              dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
            dirtyFns := dirtyFns.insert fd.name
            dirtyRawNames := recordDirtyFnRaw fd.name dirtyRawNames
            if let some opK := opKindOfFn? fd.name then
              dirtyOpKinds := dirtyOpKinds.insert opK
            else if !fd.name.startsWith "bssl_" then
              dirtyFnPtrTargets := dirtyFnPtrTargets.insert fd.name
            changed := true
      if let .classDecl cd := d then
        let shortCls := (cd.name.splitOn "__").getLastD cd.name
        if let some ci := sym.classes.get? cd.name then
          for md in cd.methods do
            let callees := fnEdges.getD s!"{cd.name}::{md.name}" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              if md.name == "__op_call" && !dirtyOpKinds.contains "op_call" then
                dirtyOpKinds := dirtyOpKinds.insert "op_call"
                changed := true
              if let some ms := ci.methods.get? md.name then
                for mi in ms do
                  if mi.isConst == md.isConst && mi.isStatic == md.isStatic &&
                      mi.params.length == md.params.length &&
                      !dirtyMeths.contains mi.mangledName then
                    dirtyMeths := dirtyMeths.insert mi.mangledName
                    dirtyFns := dirtyFns.insert mi.mangledName
                    dirtyMethNames := dirtyMethNames.insert md.name
                    if mi.isStatic && !cd.name.startsWith "bssl_" then
                      dirtyFnPtrTargets := dirtyFnPtrTargets.insert mi.mangledName
                    changed := true
          for (cIdx, c) in (List.range cd.ctors.length).zip cd.ctors do
            if !dirtyCtors.contains cd.name then
              let callees := fnEdges.getD s!"{cd.name}::__ctor_{cIdx}" []
              if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                  dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
                dirtyCtors := dirtyCtors.insert cd.name |>.insert shortCls
                for ciCtor in ci.ctors do
                  if ciCtor.params.length == c.params.length then
                    dirtyFns := dirtyFns.insert ciCtor.mangledName
                changed := true
          if !dirtyDtors.contains cd.name then
            let callees := fnEdges.getD s!"{cd.name}::__dtor" []
            if callees.any (calleeIsDirty dirtyFns dirtyMeths dirtyRawNames dirtyMethNames
                dirtyCtors dirtyDtors dirtyOpKinds dirtyFnPtrTargets) then
              dirtyDtors := dirtyDtors.insert cd.name |>.insert shortCls
              if let some dm := ci.dtorMangledName then
                dirtyFns := dirtyFns.insert dm
              changed := true
    if !changed then break
  let mut byM := sym.fnByMangled
  let baseHelperStem (nm : String) : String :=
    if nm.endsWith "__cval" || nm.endsWith "__sroa" then (nm.dropEnd 6).toString
    else if nm.endsWith "__val" || nm.endsWith "__mem" then (nm.dropEnd 5).toString
    else nm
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
            }
            byM := byM.insert cvalNm cvalFi
    clss := clss.insert cnm updatedCi
  return { sym with fnByMangled := byM, fnOverloads := ovs, classes := clss }

/-! ## Pass 3 Context, Typed Expressions & `ResolveHooks` Extension Point -/

/-- Local variable or parameter binding tracked during Pass 3 checking. -/
structure LocalVarInfo : Type where
  name : String
  ty : QualType
  isLVal : Bool := true
  isMemBacked : Bool := false
  isParam : Bool := false
  pointsToLocal : Bool := false
  constexprVal : Option Int := none
  deriving Repr, BEq, Inhabited

/-- Context threaded through Pass 3 checking and `ResolveHooks` callbacks. -/
structure CheckCtx : Type where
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
  deriving Inhabited

def CheckCtx.lookupLocal (ctx : CheckCtx) (nm : String) : Option LocalVarInfo :=
  ctx.locals.find? (·.name == nm)

def CheckCtx.pushLocal (ctx : CheckCtx) (lv : LocalVarInfo) : CheckCtx :=
  { ctx with locals := lv :: ctx.locals }

/-- Extract root variable name of an lvalue expression (`.var` / `.field` / `this->fld`). -/
def rootLValVarName? : CppExpr → Option String
  | .var nm => some nm
  | .thisExpr => some "this"
  | .arrow .thisExpr fld => some s!"this->{fld}"
  | .field base _ => rootLValVarName? base
  | _ => none

/-- Extract root variable name of a `CppLVal`. -/
def rootLValVarOfLVal : CppLVal → Option String
  | .var nm => some nm
  | .arrow .thisExpr fld => some s!"this->{fld}"
  | .dot base _ => rootLValVarOfLVal base
  | _ => none

/-- Fail closed if local `nm` (or `this->field` in a register/SROA method) is currently frozen by
a register-ABI `const T &` alias. -/
def CheckCtx.checkNotFrozenVar (ctx : CheckCtx) (nm : String) : Except String Unit := do
  if let some aliasNm := ctx.frozenLocals.get? nm then
    throw s!"cannot modify local variable '{nm}' while const reference '{aliasNm}' aliases it"
  if nm == "this" then
    if let some (fk, aliasNm) := ctx.frozenLocals.toList.find? (fun (k, _) =>
        k.startsWith "this->") then
      throw s!"cannot modify '{fk}' while const reference '{aliasNm}' aliases it"

/-- Fail closed if expression `e` refers to a frozen local variable or `this->field`. -/
def CheckCtx.checkNotFrozenExpr (ctx : CheckCtx) (e : CppExpr) : Except String Unit := do
  if let some rootNm := rootLValVarName? e then
    ctx.checkNotFrozenVar rootNm

/-- True iff the enclosing class `this` may be lowered to `.regThis` or `.sroaThis`. -/
def CheckCtx.enclosingThisMayBeNonMem (ctx : CheckCtx) : Bool :=
  match ctx.enclosingClass.bind ctx.sym.classes.get? with
  | some ci => ci.kind != .memOnly
  | none => false

/-- Record `srcNm` as frozen while register-ABI `const T &` `refNm` is in scope. -/
def CheckCtx.freezeLocalAlias (ctx : CheckCtx) (refNm srcNm : String) : CheckCtx :=
  { ctx with frozenLocals := ctx.frozenLocals.insert srcNm refNm }

def CheckCtx.localConstMap (ctx : CheckCtx) : Std.HashMap String Int :=
  ctx.locals.foldr (fun lv acc =>
    match lv.constexprVal with
    | some v => acc.insert lv.name v
    | none => acc) {}

/-- Result of bottom-up typing and rewriting a single `CppExpr`. -/
structure TypedExpr : Type where
  expr : CppExpr
  ty : QualType
  isLVal : Bool := false
  isMemBacked : Bool := false
  deriving Repr, BEq, Inhabited

/-- Recursive sub-expression checker passed into `ResolveHooks` callbacks. -/
abbrev CheckExprFn := CheckCtx → CppExpr → Except String TypedExpr

/-- Extension hooks plugging PR-CPP-2 (`ClassRaii`) and PR-CPP-3 (`OverloadStd`) cleanly into
`checkAndResolveBodies` without modifying `ConstRef.lean`. -/
structure ResolveHooks : Type where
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
def ResolveHooks.compose (h1 h2 : ResolveHooks) : ResolveHooks := {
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

/-! ## Type Compatibility, `const` Soundness & Cast Rules -/

def validateFnTargetForSig (sym : SymbolTable) (mangledName : String)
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
def tryCoerceToFnPtr (sym : SymbolTable) (retTy : QualType) (paramTys : List QualType)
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
def tryCoerceToFnRef (sym : SymbolTable) (clsNm : String) (retTy : QualType)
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
def checkValueInitMoveCopy (sym : SymbolTable) (dstTy : QualType) (src : TypedExpr)
    (ctxDesc : String) : Except String Unit := do
  if dstTy.isAnyRef then return ()
  let cls? := match dstTy.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      if sym.classes.contains nm then some nm else none
    | _ => none
  if let some cls := cls? then
    if let some ci := sym.classes.get? cls then
      let needsDtor := ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor
      let copyableReg := (ci.kind matches .regHandle _) && ci.hasCopyCtor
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
def checkValueAssignMoveCopy (sym : SymbolTable) (dstTy : QualType) (op? : Option BinOp)
    (src : TypedExpr) (ctxDesc : String) : Except String Unit := do
  let cls? := match dstTy.stripRef.ty with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
      if sym.classes.contains nm then some nm else none
    | _ => none
  if let some cls := cls? then
    if let some ci := sym.classes.get? cls then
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

/-- Verify that `src` can initialize/assign/pass into a target of type `target`. -/
partial def checkAssignCompat (sym : SymbolTable) (target : QualType) (src : TypedExpr)
    (ctxDesc : String) (abiOverride? : Option RefAbi := none)
    (enclosingCls? : Option String := none) : Except String Unit := do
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
      let sBase := stripNestedPtrConst sym srcInner.ty
      let tBase := stripNestedPtrConst sym tgtInner.ty
      let upOk := match cppClassOfType? sym sBase, cppClassOfType? sym tBase with
        | some sc, some tc => isDerivedFrom sym sc tc
        | _, _ => false
      if sBase != .void && tBase != .void && sBase != tBase && !upOk then
        throw s!"{ctxDesc}: incompatible pointer types {repr srcInner.ty} * -> {repr tgtInner.ty} *"
    | .array elemInner _ =>
      let effElem := { elemInner with isConst := srcVal.isConst || elemInner.isConst }
      checkPtrConstCompat effElem tgtInner ctxDesc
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
stateless lambdas, and overloaded function symbols when `target` is a function pointer). -/
def coerceAssignCompat (sym : SymbolTable) (target : QualType) (src : TypedExpr)
    (ctxDesc : String) (abiOverride? : Option RefAbi := none)
    (enclosingCls? : Option String := none) : Except String CppExpr := do
  match target.ty with
  | .fnPtr retTy paramTys =>
    tryCoerceToFnPtr sym retTy paramTys src ctxDesc enclosingCls?
  | .ref inner =>
    if inner.isConst then
      if let .fnPtr retTy paramTys := inner.ty then
        if abiOverride?.getD (refAbiOf sym true false inner.ty) == .valueReg then
          return ← tryCoerceToFnPtr sym retTy paramTys src ctxDesc enclosingCls?
    checkAssignCompat sym target src ctxDesc abiOverride? enclosingCls?
    pure src.expr
  | _ =>
    if let some (frCls, frRet, frPs) := lookupFnRefSig? sym target then
      return ← tryCoerceToFnRef sym frCls frRet frPs src ctxDesc enclosingCls?
    checkAssignCompat sym target src ctxDesc abiOverride? enclosingCls?
    pure src.expr

private def checkCastCompat (sym : SymbolTable) (kind : String) (isReinterpret : Bool)
    (tgt : QualType) (src : TypedExpr) (enclosingCls? : Option String := none) :
    Except String Unit := do
  let srcVal := src.ty.stripRef
  let srcTy := unwrapUnscopedEnum sym srcVal.ty
  let tgtTy := unwrapUnscopedEnum sym tgt.ty
  match srcTy, tgtTy with
  | .ptr srcIn, .ptr tgtIn =>
    checkPtrConstCompat srcIn tgtIn kind
    if !isReinterpret && kind == "static_cast" then
      let sb := unwrapUnscopedEnum sym srcIn.ty
      let tb := unwrapUnscopedEnum sym tgtIn.ty
      let relOk := match cppClassOfType? sym sb, cppClassOfType? sym tb with
        | some sc, some tc => isDerivedFrom sym sc tc || isDerivedFrom sym tc sc
        | _, _ => false
      if sb != .void && tb != .void && sb != tb && !relOk then
        throw (s!"static_cast cannot convert unrelated pointers {repr sb} * -> {repr tb} * " ++
          "(use reinterpret_cast)")
  | .nullptrTy, .ptr _ => pure ()
  | .nullptrTy, .fnPtr _ _ =>
    if isReinterpret then
      throw "reinterpret_cast cannot convert 'nullptr' to function pointer (use static_cast)"
    pure ()
  | .nullptrTy, _ =>
    throw s!"{kind}: cannot cast 'nullptr' to non-pointer type {repr tgtTy}"
  | _, .fnPtr retTy paramTys =>
    if isReinterpret then
      if !(srcTy matches .fnPtr _ _) then
        throw s!"reinterpret_cast unsupported for {repr srcTy} -> function pointer"
    else
      let _ ← tryCoerceToFnPtr sym retTy paramTys src kind enclosingCls?
  | .fnPtr _ _, _ =>
    throw s!"{kind}: cannot cast function pointer to {repr tgtTy}"
  | .ptr _, .int _ 64 | .int _ 64, .ptr _ =>
    if kind == "static_cast" then
      throw "static_cast cannot convert between pointer and integer (use reinterpret_cast)"
  | .ptr _, .int _ _ | .int _ _, .ptr _ =>
    if kind == "static_cast" then
      throw "static_cast cannot convert between pointer and integer (use reinterpret_cast)"
    else if isReinterpret then
      throw "reinterpret_cast between pointer and integer requires 64-bit integer (u64/i64)"
  | _, _ =>
    if isReinterpret && !(isIntCppTy srcTy && isIntCppTy tgtTy) then
      throw s!"reinterpret_cast unsupported for {repr srcTy} -> {repr tgtTy}"
    pure ()

private def c0F64BuiltinRetTy? : String → Option QualType
  | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
  | "c0_f64_min" | "c0_f64_max" => some (QualType.plain .f64)
  | _ => none

private partial def isLocalNonMemRef (ctx : CheckCtx) : CppExpr → Option String
  | .var nm =>
    match ctx.lookupLocal nm with
    | some lv =>
      if (!lv.isParam || !lv.ty.isRef) && (!lv.ty.isRef || !lv.isMemBacked || lv.pointsToLocal) then
        some nm
      else none
    | none => none
  | .field base _ => isLocalNonMemRef ctx base
  | .unary .deref (.unary .addrOf sub) => isLocalNonMemRef ctx sub
  | .index arr _ =>
    match arr with
    | .var nm =>
      match ctx.lookupLocal nm with
      | some lv =>
        if !lv.isParam && (lv.ty.stripRef.ty matches .array _ _) then some nm else none
      | none => none
    | _ => isLocalNonMemRef ctx arr
  | _ => none

private def resolveFnOrTableRef? (ctx : CheckCtx) (canon label : String) :
    Except String (Option TypedExpr) := do
  if let some (elemTy, len) := ctx.sym.constTables.get? canon then
    return some {
      expr := .var canon
      ty := QualType.mkConst (.array { elemTy with isConst := true } (some len))
      isLVal := true, isMemBacked := true
    }
  let cands := ctx.sym.fnOverloads.getD canon []
  match cands with
  | [fi] =>
    let ps := fi.params.map fun p => normFnPtrParamTy p.ty
    let rt := normFnPtrRetTy fi.retTy
    validateFnTargetForSig ctx.sym fi.mangledName rt ps s!"function reference '{label}'"
    return some {
      expr := mkFnRefExpr (fnPtrSigKey rt ps) fi.mangledName
      ty := QualType.plain (.fnPtr rt ps)
    }
  | _ :: _ :: _ =>
    return some {
      expr := .var canon
      ty := QualType.plain (.named [fnOvSetTag, canon] false)
    }
  | [] => pure none

private def resolveQualStaticMethodRef? (ctx : CheckCtx) (path : List String) (isG : Bool) :
    Except String (Option TypedExpr) := do
  if path.length < 2 then return none
  let clsPath := path.dropLast
  let methNm := path.getLast!
  let some clsCanon ← resolveClassInScope ctx.sym ctx.curNs ctx.curUsings clsPath isG
    | return none
  let some ci := ctx.sym.classes.get? clsCanon | return none
  let cands := ci.methods.getD methNm []
  if cands.isEmpty then return none
  let statics := cands.filter (·.isStatic)
  match statics with
  | [] =>
    throw (s!"cannot form function pointer to non-static member function " ++
      s!"'{clsCanon}::{methNm}' (pointer-to-member functions are unsupported)")
  | [mi] =>
    checkMemberAccess ctx.sym ctx.enclosingClass clsCanon mi.access
      s!"static method '{clsCanon}::{methNm}'"
    let ps := mi.params.map fun p => normFnPtrParamTy p.ty
    let rt := normFnPtrRetTy mi.retTy
    validateFnTargetForSig ctx.sym mi.mangledName rt ps s!"static method '{clsCanon}::{methNm}'"
    pure (some {
      expr := mkFnRefExpr (fnPtrSigKey rt ps) mi.mangledName
      ty := QualType.plain (.fnPtr rt ps)
    })
  | _ =>
    pure (some {
      expr := .qualVar [clsCanon, methNm] false
      ty := QualType.plain (.named [methodOvSetTag, clsCanon, methNm] false)
    })

private def isMemOnlyStackQualTy (sym : SymbolTable) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .array _ _ => true
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => ci.kind == .memOnly
    | none => false
  | _ => false

private partial def validateCppLocalArrayDims (nm : String) (qt : QualType) :
    Except String Unit := do
  match qt.ty with
  | .array elem (some n) =>
    if n == 0 then throw s!"local array '{nm}' length must be positive"
    validateCppLocalArrayDims nm elem
  | .array _ none =>
    throw s!"local array '{nm}' requires an explicit constant length"
  | _ => pure ()

/-! ## Pass 3: Bottom-Up Expression & Statement Checker -/

mutual
  /-- Type-check and rewrite a single expression bottom-up using `hooks`. -/
  partial def checkExpr (hooks : ResolveHooks) (ctx : CheckCtx) (e : CppExpr) :
      Except String TypedExpr := do
    match e with
    | .intLit v suf isDec =>
      let ct := cppTypeOfC0Int (intLitType v suf isDec)
      pure { expr := e, ty := QualType.plain ct }
    | .floatLit _ => pure { expr := e, ty := QualType.plain .f64 }
    | .boolLit _ => pure { expr := e, ty := QualType.plain .bool }
    | .nullptr => pure { expr := .nullptr, ty := QualType.plain .nullptrTy }
    | .thisExpr =>
      match ctx.enclosingClass with
      | some cls =>
        let inner : QualType := { ty := .structTag [cls] false, isConst := ctx.thisIsConst }
        let ptrTy := QualType.plain (.ptr inner)
        pure { expr := .thisExpr, ty := ptrTy, isLVal := false, isMemBacked := false }
      | none => throw "'this' is only valid inside a non-static member function"
    | .var nm =>
      if let some lv := ctx.lookupLocal nm then
        return {
          expr := .var nm, ty := lv.ty, isLVal := lv.isLVal, isMemBacked := lv.isMemBacked
        }
      if let some hooked ← hooks.resolveUnqualIdent ctx nm then
        return hooked
      if let some (cty, val) ← resolveConstInScope ctx.sym ctx.curNs ctx.curUsings [nm] false then
        return { expr := mkConstLiteralExpr ctx.sym cty val, ty := cty, isLVal := false }
      if let some canon ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings [nm] false then
        if let some hit ← resolveFnOrTableRef? ctx canon nm then
          return hit
      throw s!"unbound identifier '{nm}'"
    | .qualVar path isG =>
      if let some (cty, val) ← resolveConstInScope ctx.sym ctx.curNs ctx.curUsings path isG then
        return { expr := mkConstLiteralExpr ctx.sym cty val, ty := cty, isLVal := false }
      if let some canon ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings path isG then
        if let some hit ← resolveFnOrTableRef? ctx canon (String.intercalate "::" path) then
          return hit
      if let some hit ← resolveQualStaticMethodRef? ctx path isG then
        return hit
      throw s!"unbound qualified identifier '{String.intercalate "::" path}'"
    | .cast ty sub =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let ts ← checkExpr hooks ctx sub
      checkCastCompat ctx.sym "C-style cast" false rty ts ctx.enclosingClass
      if let .fnPtr retTy paramTys := rty.ty then
        let ce ← tryCoerceToFnPtr ctx.sym retTy paramTys ts "C-style cast" ctx.enclosingClass
        return { expr := ce, ty := rty }
      pure { expr := .cast rty ts.expr, ty := rty }
    | .staticCast ty sub =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let ts ← checkExpr hooks ctx sub
      checkCastCompat ctx.sym "static_cast" false rty ts ctx.enclosingClass
      if let .fnPtr retTy paramTys := rty.ty then
        let ce ← tryCoerceToFnPtr ctx.sym retTy paramTys ts "static_cast" ctx.enclosingClass
        return { expr := ce, ty := rty }
      pure { expr := .cast rty ts.expr, ty := rty }
    | .reinterpretCast ty sub =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let ts ← checkExpr hooks ctx sub
      checkCastCompat ctx.sym "reinterpret_cast" true rty ts ctx.enclosingClass
      pure { expr := .cast rty ts.expr, ty := rty }
    | .sizeofTy ty =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      pure { expr := .sizeofTy rty, ty := QualType.plain CppType.u64 }
    | .alignofTy ty =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      let c0ty ← qualTypeToLayoutC0Type ctx.sym rty
      let (_, al) ← typeSizeAlign (buildCppLayoutEnv ctx.sym) c0ty
      pure { expr := .intLit (Int.ofNat al) .ull true, ty := QualType.plain CppType.u64 }
    | .sizeofExpr sub =>
      let ts ← checkExpr hooks { ctx with inUnevaluated := true } sub
      let innerTy := ts.ty.stripRef
      let expr' := match innerTy.ty with
        | .nullptrTy => .sizeofTy (QualType.plain (.ptr (QualType.plain .void)))
        | .bool | .int _ _ | .f64 | .ptr _ | .fnPtr _ _ | .enumTag _ _
        | .structTag [_] _ | .unionTag [_] _ | .named [_] _ | .array _ (some _) =>
          .sizeofTy innerTy
        | _ => .sizeofExpr ts.expr
      pure { expr := expr', ty := QualType.plain CppType.u64 }
    | .offsetof ty fld =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      pure { expr := .offsetof rty fld, ty := QualType.plain CppType.u64 }
    | .unary op sub =>
      let ts ← checkExpr hooks ctx sub
      if let some hooked ← hooks.resolveUnaryOp ctx op ts then
        return hooked
      let sVal := ts.ty.stripRef
      let sTy := unwrapUnscopedEnum ctx.sym sVal.ty
      match op with
      | .deref =>
        match sTy with
        | .ptr inner =>
          pure { expr := .unary .deref ts.expr, ty := inner, isLVal := true, isMemBacked := true }
        | _ => throw s!"cannot dereference non-pointer type {repr sTy}"
      | .addrOf =>
        if ts.ty.isRef then
          let inner := ts.ty.stripRef
          if !ts.isMemBacked && !ctx.inUnevaluated then
            throw "cannot take address of register-ABI 'const T &' (<=8B value reference)"
          else
            pure { expr := .unary .addrOf ts.expr, ty := QualType.plain (.ptr inner) }
        else if !ts.isLVal then
          throw "cannot take address of rvalue"
        else if !ts.isMemBacked && !ctx.inUnevaluated then
          throw "cannot take address of local variable in C++0 (C0 has no stack alloca)"
        else
          pure { expr := .unary .addrOf ts.expr, ty := QualType.plain (.ptr sVal) }
      | .lognot =>
        if let some condConv ← hooks.resolveCondConv ctx ts then
          return { expr := .unary .lognot condConv.expr, ty := QualType.plain .bool }
        if (scopedEnumInfo? ctx.sym sTy).isSome then
          throw "cannot apply '!' to scoped enum; compare explicitly or use static_cast"
        pure { expr := .unary .lognot ts.expr, ty := QualType.plain .bool }
      | .neg | .pos | .bitnot =>
        if (scopedEnumInfo? ctx.sym sTy).isSome then
          throw "cannot apply arithmetic/bitwise unary operator to scoped enum"
        let rty := if sTy == .f64 then .f64 else intPromoteExact sTy
        pure { expr := .unary op ts.expr, ty := QualType.plain rty }
    | .binary op lhs rhs =>
      let tl ← checkExpr hooks ctx lhs
      let tr ← checkExpr hooks ctx rhs
      if let some hooked ← hooks.resolveBinaryOp ctx op tl tr then
        return hooked
      let lt := unwrapUnscopedEnum ctx.sym tl.ty.stripRef.ty
      let rt := unwrapUnscopedEnum ctx.sym tr.ty.stripRef.ty
      -- Scoped enum comparison only between identical scoped enum types
      if (scopedEnumInfo? ctx.sym lt).isSome || (scopedEnumInfo? ctx.sym rt).isSome then
        if lt != rt then
          throw s!"incompatible operands involving scoped enum: {repr lt} vs {repr rt}"
        match op with
        | .eq | .ne | .lt | .le | .gt | .ge =>
          return { expr := .binary op tl.expr tr.expr, ty := QualType.plain .bool }
        | _ =>
          throw ("arithmetic/bitwise operators are disallowed on scoped " ++
            "'enum class' (use static_cast)")
      -- `nullptr` only compares with pointers or `nullptr` via `==` / `!=`
      if lt == .nullptrTy || rt == .nullptrTy then
        match op with
        | .eq | .ne =>
          let ok := (lt == .nullptrTy && (rt == .nullptrTy || (rt matches .ptr _))) ||
                    (rt == .nullptrTy && (lt == .nullptrTy || (lt matches .ptr _)))
          if !ok then throw "can only compare 'nullptr' with a pointer type"
          return { expr := .binary op tl.expr tr.expr, ty := QualType.plain .bool }
        | _ => throw "invalid operator applied to 'nullptr'"
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge =>
        pure { expr := .binary op tl.expr tr.expr, ty := QualType.plain .bool }
      | .logand | .logor =>
        let l' ← (hooks.resolveCondConv ctx tl).map (·.getD tl)
        let r' ← (hooks.resolveCondConv ctx tr).map (·.getD tr)
        pure { expr := .binary op l'.expr r'.expr, ty := QualType.plain .bool }
      | .shl | .shr =>
        pure { expr := .binary op tl.expr tr.expr, ty := QualType.plain (intPromoteExact lt) }
      | .add =>
        match lt, rt with
        | .ptr _, _ => pure { expr := .binary .add tl.expr tr.expr, ty := QualType.plain lt }
        | _, .ptr _ => pure { expr := .binary .add tl.expr tr.expr, ty := QualType.plain rt }
        | _, _ =>
          let ut ← usualArithCpp lt rt
          pure { expr := .binary .add tl.expr tr.expr, ty := QualType.plain ut }
      | .sub =>
        match lt, rt with
        | .ptr _, .ptr _ =>
          pure { expr := .binary .sub tl.expr tr.expr, ty := QualType.plain CppType.i64 }
        | .ptr _, _ => pure { expr := .binary .sub tl.expr tr.expr, ty := QualType.plain lt }
        | _, _ =>
          let ut ← usualArithCpp lt rt
          pure { expr := .binary .sub tl.expr tr.expr, ty := QualType.plain ut }
      | _ =>
        let ut ← usualArithCpp lt rt
        pure { expr := .binary op tl.expr tr.expr, ty := QualType.plain ut }
    | .ternary cond thn els =>
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      let tt ← checkExpr hooks ctx thn
      let te ← checkExpr hooks ctx els
      let t1 := unwrapUnscopedEnum ctx.sym tt.ty.stripRef.ty
      let t2 := unwrapUnscopedEnum ctx.sym te.ty.stripRef.ty
      let (resTy, thnE, elsE) : QualType × CppExpr × CppExpr ←
        if isArithCppTy t1 && isArithCppTy t2 then
          pure (QualType.plain (← usualArithCpp t1 t2), tt.expr, te.expr)
        else match t1, t2 with
          | .ptr p1, .ptr p2 =>
            let mergedC := p1.isConst || p2.isConst
            if p1.ty == .void || p2.ty == .void then
              let rty := QualType.plain (.ptr { ty := .void, isConst := mergedC })
              pure (rty, tt.expr, te.expr)
            else if p1.ty == p2.ty then
              let rty := QualType.plain (.ptr { ty := p1.ty, isConst := mergedC })
              pure (rty, tt.expr, te.expr)
            else
              match cppClassOfType? ctx.sym p1.ty, cppClassOfType? ctx.sym p2.ty with
              | some c1, some c2 =>
                if let some anc := commonAncestor? ctx.sym c1 c2 then
                  let rty :=
                    QualType.plain (.ptr { ty := .structTag [anc] false, isConst := mergedC })
                  let tCast := if c1 == anc then tt.expr else .cast rty tt.expr
                  let eCast := if c2 == anc then te.expr else .cast rty te.expr
                  pure (rty, tCast, eCast)
                else
                  throw s!"incompatible '?:' pointer branch types: {repr t1} vs {repr t2}"
              | _, _ =>
                throw s!"incompatible '?:' pointer branch types: {repr t1} vs {repr t2}"
          | .ptr _, .nullptrTy => pure (QualType.plain t1, tt.expr, te.expr)
          | .nullptrTy, .ptr _ => pure (QualType.plain t2, tt.expr, te.expr)
          | .fnPtr ret1 ps1, _ =>
            let e2 ← tryCoerceToFnPtr ctx.sym ret1 ps1 te "'?:' branch" ctx.enclosingClass
            pure (QualType.plain t1, tt.expr, e2)
          | _, .fnPtr ret2 ps2 =>
            let e1 ← tryCoerceToFnPtr ctx.sym ret2 ps2 tt "'?:' branch" ctx.enclosingClass
            pure (QualType.plain t2, e1, te.expr)
          | _, _ =>
            if t1 == t2 then pure (QualType.plain t1, tt.expr, te.expr)
            else
              -- ISO C++ [expr.cond]/7: two distinct stateless lambdas of matching signature
              -- in `?:` both decay to their common function-pointer type!
              if let (some c1, some c2) :=
                  (cppClassOfType? ctx.sym t1, cppClassOfType? ctx.sym t2) then
                if let (some ci1, some ci2) :=
                    (ctx.sym.classes.get? c1, ctx.sym.classes.get? c2) then
                  if let (some [inv1], some [_]) :=
                      (ci1.methods.get? "__invoke", ci2.methods.get? "__invoke") then
                    let rt := normFnPtrRetTy inv1.retTy
                    let ps := inv1.params.map fun p => normFnPtrParamTy p.ty
                    let fpQt := QualType.plain (.fnPtr rt ps)
                    let e1 ← tryCoerceToFnPtr ctx.sym rt ps tt "'?:' branch" ctx.enclosingClass
                    let e2 ← tryCoerceToFnPtr ctx.sym rt ps te "'?:' branch" ctx.enclosingClass
                    pure (fpQt, e1, e2)
                  else throw s!"incompatible '?:' branch types: {repr t1} vs {repr t2}"
                else throw s!"incompatible '?:' branch types: {repr t1} vs {repr t2}"
              else throw s!"incompatible '?:' branch types: {repr t1} vs {repr t2}"
      pure { expr := .ternary tc.expr thnE elsE, ty := resTy }
    | .field base fld =>
      let tb ← checkExpr hooks ctx base
      if let some hooked ← hooks.checkFieldAccess ctx tb fld false then
        return hooked
      let bVal := tb.ty.stripRef
      let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass bVal.ty fld
      let fty := { fi.ty with isConst := bVal.isConst || fi.ty.isConst }
      let isMem := tb.isMemBacked ||
        (tb.ty.isRef && refAbiOf ctx.sym bVal.isConst false bVal.ty == .memPtr)
      pure {
        expr := projectBaseExpr tb.expr depth fld false
        ty := fty, isLVal := tb.isLVal, isMemBacked := isMem
      }
    | .arrow ptr fld =>
      let tp ← checkExpr hooks ctx ptr
      if let some hooked ← hooks.checkFieldAccess ctx tp fld true then
        return hooked
      let pVal := tp.ty.stripRef
      match pVal.ty with
      | .ptr inner =>
        let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass inner.ty fld
        let fty := { fi.ty with isConst := inner.isConst || fi.ty.isConst }
        pure {
          expr := projectBaseExpr tp.expr depth fld true
          ty := fty, isLVal := true, isMemBacked := true
        }
      | other => throw s!"'->' requires pointer type, got {repr other}"
    | .index arr idx =>
      let ta ← checkExpr hooks ctx arr
      let ti ← checkExpr hooks ctx idx
      if let some hooked ← hooks.resolveIndex ctx ta ti then
        return hooked
      let aVal := ta.ty.stripRef
      match aVal.ty with
      | .ptr elem =>
        pure { expr := .index ta.expr ti.expr, ty := elem, isLVal := true, isMemBacked := true }
      | .array elem _ =>
        let elemTy := { elem with isConst := aVal.isConst || elem.isConst }
        pure { expr := .index ta.expr ti.expr, ty := elemTy, isLVal := true, isMemBacked := true }
      | other => throw s!"subscript '[]' on non-pointer/array type {repr other}"
    | .call fnPath isG args =>
      let targs ← args.mapM (checkExpr hooks ctx)
      if let some hooked ← hooks.resolveCall ctx fnPath isG targs then
        return hooked
      if !isG && fnPath.length == 1 then
        if let some bt := c0BuiltinRetTy? fnPath.head! <|> c0F64BuiltinRetTy? fnPath.head! then
          return { expr := .call fnPath true (targs.map (·.expr)), ty := bt }
      let some stem ← resolveFnStemInScope ctx.sym ctx.curNs ctx.curUsings fnPath isG
        | throw s!"unknown function '{String.intercalate "::" fnPath}'"
      let cands := ctx.sym.fnOverloads.getD stem []
      match cands with
      | [] =>
        match ctx.sym.fnByMangled.get? stem with
        | some fi => checkDirectCall hooks ctx fi targs
        | none => throw s!"unknown function '{stem}'"
      | [fi] => checkDirectCall hooks ctx fi targs
      | _ =>
        throw (s!"overloaded function '{stem}' has {cands.length} candidates " ++
          "(requires OverloadStd resolution)")
    | .callExpr callee args =>
      if let some hooked ← hooks.resolveSpecialExpr ctx (checkExpr hooks) e then
        return hooked
      let tc ← checkExpr hooks ctx callee
      let targs ← args.mapM (checkExpr hooks ctx)
      if let .fnPtr retTy paramTys := tc.ty.stripRef.ty then
        checkIndirectFnPtrCall hooks ctx tc.expr retTy paramTys targs
      else
        match ← hooks.resolveMethodCall ctx tc "__op_call" false targs with
        | some r => pure r
        | none =>
          throw ("expression is not callable " ++
            "(requires function pointer or class with 'operator()')")
    | .methodCall obj meth args =>
      let to ← checkExpr hooks ctx obj
      let targs ← args.mapM (checkExpr hooks ctx)
      match ← hooks.resolveMethodCall ctx to meth false targs with
      | some r => pure r
      | none =>
        throw s!"method call '.{meth}(...)' is not resolved (requires ClassRaii/OverloadStd)"
    | .arrowMethodCall ptr meth args =>
      let tp ← checkExpr hooks ctx ptr
      let targs ← args.mapM (checkExpr hooks ctx)
      match ← hooks.resolveMethodCall ctx tp meth true targs with
      | some r => pure r
      | none =>
        throw s!"method call '->{meth}(...)' is not resolved (requires ClassRaii/OverloadStd)"
    | .tupleLit es =>
      let tes ← es.mapM (checkExpr hooks ctx)
      pure { expr := .tupleLit (tes.map (·.expr)), ty := QualType.plain (.tuple (tes.map (·.ty))) }
    | .lambda _ _ _ _ _ _ =>
      throw "lambda expressions require the full C++0 pipeline (compileCpp0ToC0)"
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ =>
      throw "internal error: uninstantiated template expression reached Pass 3"
    | .ctorCall _ _ | .stdMove _ | .stdCall _ _ _ | .optSome _ _ | .optNone _
    | .expOk _ _ _ | .expErr _ _ _ | .spanMake _ _ _ =>
      if let .stdMove sub := e then
        ctx.checkNotFrozenExpr sub
      match ← hooks.resolveSpecialExpr ctx (checkExpr hooks) e with
      | some r => pure r
      | none => throw s!"unsupported Tier 1 expression in core pipeline: {repr e}"

  private partial def checkDirectCall (hooks : ResolveHooks) (ctx : CheckCtx)
      (fi : FnInfo) (targs : List TypedExpr) : Except String TypedExpr := do
    if targs.length > fi.params.length then
      throw (s!"too many arguments in call to '{fi.mangledName}': " ++
        s!"expected {fi.params.length}, got {targs.length}")
    let mut finalArgs : List TypedExpr := targs
    if targs.length < fi.params.length then
      for p in fi.params.drop targs.length do
        match p.defaultVal with
        | some defE =>
          let td ← checkExpr hooks ctx defE
          finalArgs := finalArgs ++ [td]
        | none =>
          throw (s!"too few arguments in call to '{fi.mangledName}': " ++
            s!"expected {fi.params.length}, got {targs.length}")
    let mut finalExprs : List CppExpr := []
    for idx in [:fi.params.length] do
      let p := fi.params[idx]!
      let a := finalArgs[idx]!
      let abi? := match p.ty.ty with
        | .ref inner => some (fnParamRefAbiAt ctx.sym fi.mangledName idx inner)
        | _ => none
      let ce ← coerceAssignCompat ctx.sym p.ty a s!"argument to '{fi.mangledName}'" abi?
        ctx.enclosingClass
      if !p.ty.isAnyRef then
        checkValueInitMoveCopy ctx.sym p.ty a s!"argument to '{fi.mangledName}'"
        hooks.checkCopyable ctx p.ty
      finalExprs := finalExprs ++ [ce]
    pure {
      expr := .call [fi.mangledName] true finalExprs
      ty := fi.retTy
      isLVal := fi.retTy.isRef
      isMemBacked := fi.retTy.isRef
    }

  partial def checkIndirectFnPtrCallWith
      (coerceArg : SymbolTable → QualType → TypedExpr → String → Option RefAbi →
        Except String CppExpr)
      (hooks : ResolveHooks) (ctx : CheckCtx)
      (calleeExpr : CppExpr) (retTy : QualType) (paramTys : List QualType)
      (targs : List TypedExpr) : Except String TypedExpr := do
    if targs.length != paramTys.length then
      throw (s!"function-pointer call arity mismatch: " ++
        s!"expected {paramTys.length}, got {targs.length}")
    let sigPs : List ParamDecl := paramTys.zipIdx.map fun (pt, k) =>
      { ty := normFnPtrParamTy pt, name := some s!"__fp_{k}" }
    let mut finalExprs : List CppExpr := []
    for idx in [:paramTys.length] do
      let pt := sigPs[idx]!.ty
      let a := targs[idx]!
      let abi? := match pt.ty with
        | .ref inner => some (fnParamRefAbiForSig ctx.sym false retTy sigPs idx inner)
        | _ => none
      let ce ← coerceArg ctx.sym pt a "argument to function-pointer call" abi?
      if !pt.isAnyRef then
        checkValueInitMoveCopy ctx.sym pt a "argument to function-pointer call"
        hooks.checkCopyable ctx pt
      finalExprs := finalExprs ++ [ce]
    let sigKey := fnPtrSigKey retTy paramTys
    pure {
      expr := mkFnCallExpr sigKey calleeExpr finalExprs
      ty := retTy
      isLVal := retTy.isRef
      isMemBacked := retTy.isRef
    }

  partial def checkIndirectFnPtrCall (hooks : ResolveHooks) (ctx : CheckCtx)
      (calleeExpr : CppExpr) (retTy : QualType) (paramTys : List QualType)
      (targs : List TypedExpr) : Except String TypedExpr :=
    checkIndirectFnPtrCallWith
      (fun sym pt a desc abi? => coerceAssignCompat sym pt a desc abi? ctx.enclosingClass)
      hooks ctx calleeExpr retTy paramTys targs

  /-- Validate mutability and type of an assignable `CppLVal`. -/
  partial def checkLValMutable (hooks : ResolveHooks) (ctx : CheckCtx) (lv : CppLVal) :
      Except String (CppLVal × QualType) := do
    match lv with
    | .var nm =>
      ctx.checkNotFrozenVar nm
      match ctx.lookupLocal nm with
      | some loc =>
        if loc.ty.isConst then
          throw s!"cannot modify const variable '{nm}'"
        match loc.ty.ty with
        | .ref inner | .rvalRef inner =>
          if inner.isConst then
            throw s!"cannot modify object through const reference '{nm}'"
          pure (.var nm, inner)
        | _ => pure (.var nm, loc.ty)
      | none =>
        match ← hooks.resolveUnqualIdent ctx nm with
        | some te =>
          ctx.checkNotFrozenExpr te.expr
          if te.ty.stripRef.isConst then
            throw s!"cannot modify const member '{nm}'"
          match resolvedExprToLVal? te.expr with
          | some lv' => pure (lv', te.ty.stripRef)
          | none => throw s!"cannot assign to non-lvalue member '{nm}'"
        | none => throw s!"unbound variable '{nm}' in assignment"
    | .deref p =>
      let tp ← checkExpr hooks ctx p
      match tp.ty.stripRef.ty with
      | .ptr inner =>
        if inner.isConst then
          throw "cannot write through pointer to const ('const T *')"
        pure (.deref tp.expr, inner)
      | other => throw s!"cannot dereference non-pointer {repr other} in assignment"
    | .arrow p fld =>
      let tp ← checkExpr hooks ctx p
      ctx.checkNotFrozenExpr (.arrow tp.expr fld)
      match tp.ty.stripRef.ty with
      | .ptr inner =>
        if inner.isConst then
          throw s!"cannot modify field '{fld}' through pointer to const"
        let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass inner.ty fld
        if fi.ty.isConst then
          throw s!"cannot modify const field '{fld}'"
        pure (projectArrowBaseLVal tp.expr depth fld, fi.ty)
      | other => throw s!"'->' on non-pointer {repr other} in assignment"
    | .index a i =>
      let ta ← checkExpr hooks ctx a
      let ti ← checkExpr hooks ctx i
      let aVal := ta.ty.stripRef
      match aVal.ty with
      | .ptr elem =>
        if elem.isConst then
          throw "cannot write to element of const pointer/array"
        pure (.index ta.expr ti.expr, elem)
      | .array elem _ =>
        if aVal.isConst || elem.isConst then
          throw "cannot write to element of const pointer/array"
        pure (.index ta.expr ti.expr, elem)
      | other => throw s!"subscript assignment on non-pointer/array {repr other}"
    | .dot base fld =>
      if let .index a i := base then
        let ta ← checkExpr hooks ctx a
        if !(ta.ty.stripRef.ty matches .ptr _ | .array _ _) then
          return ← checkLValMutable hooks ctx (.exprDot (.index a i) fld)
      if let some rootNm := rootLValVarOfLVal lv then
        ctx.checkNotFrozenVar rootNm
      let (base', baseTy) ← checkLValMutable hooks ctx base
      let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass baseTy.ty fld
      if fi.ty.isConst then
        throw s!"cannot modify const field '{fld}'"
      pure (projectBaseLVal base' depth fld, fi.ty)
    | .exprDot base fld =>
      let tb ← checkExpr hooks ctx base
      if !tb.isLVal then
        throw s!"cannot modify field '{fld}' of non-lvalue expression"
      if tb.ty.stripRef.isConst then
        throw s!"cannot modify field '{fld}' of const object"
      let (fi, depth) ← lookupClassFieldChain ctx.sym ctx.enclosingClass tb.ty.stripRef.ty fld
      if fi.ty.isConst then
        throw s!"cannot modify const field '{fld}'"
      let bExpr := (List.range depth).foldl (fun acc _ => CppExpr.field acc "__base") tb.expr
      pure (.exprDot bExpr fld, fi.ty)

  private partial def applyUsingToCtx (ctx : CheckCtx) (u : UsingDecl) :
      Except String CheckCtx := do
    let curU := ctx.curUsings
    match u with
    | .namespaceDirective path isG =>
      let tgt :=
        if isG then path
        else
          let cand? := (enclosingNsPrefixes ctx.curNs).findSome? fun pfx =>
            let full := pfx ++ path
            let k := manglePath full
            if ctx.sym.nsFns.contains k || ctx.sym.nsTypes.contains k ||
               ctx.sym.nsClasses.contains k || ctx.sym.nsEnums.contains k ||
               ctx.sym.nsConsts.contains k then some full
            else none
          cand?.getD path
      let nsList := if curU.usingNamespaces.contains tgt then curU.usingNamespaces
        else curU.usingNamespaces ++ [tgt]
      pure { ctx with curUsings := { curU with usingNamespaces := nsList } }
    | .symbolImport path isG =>
      let some shortNm := path.getLast? | throw "empty 'using' symbol import"
      let resolved := if isG then path else ctx.curNs ++ path
      pure {
        ctx with
        curUsings := { curU with symbolImports := curU.symbolImports.insert shortNm resolved }
      }
    | .typeAlias alias target =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs curU target
      pure {
        ctx with
        curUsings := { curU with typeAliases := curU.typeAliases.insert alias rty }
      }

  private partial def deduceAutoType (ctx : CheckCtx) (declTy : QualType) (ti : TypedExpr) :
      Except String QualType := do
    if ti.ty.ty == .nullptrTy then
      throw "cannot deduce 'auto' from 'nullptr': ambiguous pointer type"
    if ti.ty.ty == .void then
      throw "cannot deduce 'auto' from 'void' expression"
    if let .named [tag, stem] false := ti.ty.ty then
      if tag == fnOvSetTag then
        throw (s!"cannot deduce 'auto' from overloaded function '{stem}' " ++
          "(specify explicit function-pointer type)")
    if let .named [tag, cls, mth] false := ti.ty.ty then
      if tag == methodOvSetTag then
        throw (s!"cannot deduce 'auto' from overloaded static method '{cls}::{mth}' " ++
          "(specify explicit function-pointer type)")
    let iv := ti.ty.stripRef
    match declTy.ty with
    | .auto =>
      pure { ty := iv.ty, isConst := declTy.isConst }
    | .ref inner =>
      if inner.ty == .auto then
        let c := inner.isConst || iv.isConst
        let refTy := QualType.plain (.ref { ty := iv.ty, isConst := c })
        let abi? :=
          if !c then some .memPtr
          else if localConstRefIsMemBacked ctx.sym ti.expr ti.isMemBacked then some .memPtr
          else some (refAbiOf ctx.sym true false iv.ty)
        checkAssignCompat ctx.sym refTy ti "auto reference deduction" abi? ctx.enclosingClass
        pure refTy
      else throw s!"unsupported auto reference pattern {repr declTy}"
    | .ptr inner =>
      if inner.ty == .auto then
        match iv.ty with
        | .ptr pElem =>
          let elem' := { pElem with isConst := inner.isConst || pElem.isConst }
          pure { ty := .ptr elem', isConst := declTy.isConst }
        | .array aElem _ =>
          let elem' := { aElem with isConst := inner.isConst || iv.isConst || aElem.isConst }
          pure { ty := .ptr elem', isConst := declTy.isConst }
        | other => throw s!"cannot deduce 'auto *' from non-pointer type {repr other}"
      else throw s!"unsupported auto pointer pattern {repr declTy}"
    | _ => pure declTy

  /-- Check and rewrite a sequence of statements, returning `(checkedStmts, updatedCtx)`. -/
  partial def checkStmtList (hooks : ResolveHooks) (ctx : CheckCtx) (stmts : List CppStmt) :
      Except String (List CppStmt × CheckCtx) := do
    let mut curCtx := ctx
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', nextCtx) ← checkStmt hooks curCtx s
      curCtx := nextCtx
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, curCtx)

  /-- Check and rewrite a single statement, returning `(checkedStmt, updatedCtx)`. -/
  partial def checkStmt (hooks : ResolveHooks) (ctx : CheckCtx) (s : CppStmt) :
      Except String (CppStmt × CheckCtx) := do
    if let some (s', newLocs) ← hooks.resolveSpecialStmt ctx (checkExpr hooks) s then
      let mut ctx' := newLocs.foldl CheckCtx.pushLocal ctx
      if let .decl rty nm (.expr initE) := s' then
        if let .ref inner := rty.ty then
          if inner.isConst then
            if let some lv := newLocs.find? (·.name == nm) then
              if let some rootNm := rootLValVarName? initE then
                if !lv.isMemBacked then
                  if let some srcLv := ctx.lookupLocal rootNm then
                    if !srcLv.isMemBacked && !srcLv.ty.stripRef.isConst then
                      ctx' := ctx'.freezeLocalAlias nm rootNm
                if rootNm.startsWith "this->" && !ctx.thisIsConst &&
                    ctx.enclosingThisMayBeNonMem then
                  ctx' := ctx'.freezeLocalAlias nm rootNm
      return (s', ctx')
    match s with
    | .empty => pure (.empty, ctx)
    | .usingStmt u =>
      let ctx' ← applyUsingToCtx ctx u
      pure (.empty, ctx')
    | .block ss =>
      let (ss', _) ← checkStmtList hooks ctx ss
      pure (.block ss', ctx)
    | .autoDecl declTy nm init =>
      let ti ← checkExpr hooks ctx init
      let deduced ← deduceAutoType ctx declTy ti
      if !deduced.isAnyRef then
        checkValueInitMoveCopy ctx.sym deduced ti s!"initialization of '{nm}'"
        hooks.checkCopyable ctx deduced
      let isMem := match deduced.ty with
        | .ref inner =>
          if !inner.isConst then true
          else if localConstRefIsMemBacked ctx.sym ti.expr ti.isMemBacked then true
          else refAbiOf ctx.sym true false inner.ty == .memPtr
        | _ =>
          let canProm := if ctx.promoteScalarAddr then isPromotableLocalQualTy ctx.sym deduced
            else (cppClassOfType? ctx.sym deduced.ty).isSome
          isMemOnlyStackQualTy ctx.sym deduced || (canProm && ctx.addrTakenLocals.contains nm)
      let cval? :=
        if deduced.isConst && !deduced.isRef && (isIntCppTy deduced.ty ||
            (scopedEnumInfo? ctx.sym deduced.ty).isSome) then
          (evalCppConstInt ctx.sym ctx.curNs ctx.curUsings ctx.localConstMap ti.expr).toOption.map
            (normalizeIntConstForTy ctx.sym deduced)
        else none
      let ptsLoc := deduced.isRef && (isLocalNonMemRef ctx ti.expr).isSome
      let lv : LocalVarInfo := {
        name := nm, ty := deduced, isLVal := true, isMemBacked := isMem
        pointsToLocal := ptsLoc, constexprVal := cval?
      }
      let mut nextCtx := ctx.pushLocal lv
      if let .ref inner := deduced.ty then
        if inner.isConst && ti.isLVal && !ti.ty.stripRef.isConst then
          if let some rootNm := rootLValVarName? ti.expr then
            if !isMem || (rootNm.startsWith "this->" && ctx.enclosingThisMayBeNonMem) then
              nextCtx := nextCtx.freezeLocalAlias nm rootNm
      pure (.decl deduced nm (.expr ti.expr), nextCtx)
    | .structBindDecl isConst isRef vars init =>
      let ti ← checkExpr hooks ctx init
      let elemTys ← match ← hooks.resolveStructBindTypes ctx ti with
        | some ts => pure ts
        | none => match ti.ty.ty with
          | .tuple ts => pure ts
          | other =>
            throw s!"structured binding 'auto [...]' requires multi-return tuple, got {repr other}"
      if elemTys.length != vars.length then
        throw (s!"structured binding arity mismatch: {vars.length} names for " ++
          s!"{elemTys.length}-element return tuple")
      if isRef then
        throw "reference structured binding 'auto & [...]' is not supported on multi-return tuples"
      match ti.expr with
      | .call fn isG args =>
        let mut targets : List CppCallTarget := []
        let mut nextCtx := ctx
        for (v, ety) in vars.zip elemTys do
          let bty := { ety with isConst := isConst || ety.isConst }
          if v.isDiscard then
            targets := targets ++ [.discard]
          else
            targets := targets ++ [.decl bty v.name]
            nextCtx := nextCtx.pushLocal { name := v.name, ty := bty }
        pure (.callStmt targets fn isG args, nextCtx)
      | _ => throw "structured binding initializer must be a multi-return function call"
    | .decl ty nm init =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
      if !rty.isRef && (rty.ty matches .array _ _) then
        validateCppLocalArrayDims nm rty
      let (init', cval?, teOpt) ← match init with
        | .expr e =>
          let te ← checkExpr hooks ctx e
          let abi? := match rty.ty with
            | .ref inner =>
              if !inner.isConst then some .memPtr
              else if localConstRefIsMemBacked ctx.sym te.expr te.isMemBacked then some .memPtr
              else some (refAbiOf ctx.sym true false inner.ty)
            | _ => none
          let ce ← coerceAssignCompat ctx.sym rty te s!"initialization of '{nm}'" abi?
            ctx.enclosingClass
          if !rty.isAnyRef then
            checkValueInitMoveCopy ctx.sym rty te s!"initialization of '{nm}'"
            hooks.checkCopyable ctx rty
          let cv? :=
            if rty.isConst && !rty.isRef && (isIntCppTy rty.ty ||
                (scopedEnumInfo? ctx.sym rty.ty).isSome) then
              (evalCppConstInt ctx.sym ctx.curNs ctx.curUsings
                ctx.localConstMap ce).toOption.map (normalizeIntConstForTy ctx.sym rty)
            else none
          pure (CppInitVal.expr ce, cv?, some { te with expr := ce })
        | .zeroInit =>
          if rty.isRef then
            throw s!"reference variable '{nm}' must be initialized"
          if rty.ty matches .fnPtr _ _ then
            pure (CppInitVal.expr mkFnNullExpr, none, none)
          else
            pure (CppInitVal.zeroInit, none, none)
        | .ctorArgs _ =>
          throw s!"constructor initialization of '{nm}' requires ClassRaii resolution"
      let isMem := match rty.ty with
        | .ref inner =>
          if !inner.isConst then true
          else match teOpt with
            | some te => localConstRefIsMemBacked ctx.sym te.expr te.isMemBacked ||
                refAbiOf ctx.sym true false inner.ty == .memPtr
            | none => refAbiOf ctx.sym inner.isConst false inner.ty == .memPtr
        | _ =>
          let canProm := if ctx.promoteScalarAddr then isPromotableLocalQualTy ctx.sym rty
            else (cppClassOfType? ctx.sym rty.ty).isSome
          isMemOnlyStackQualTy ctx.sym rty || (canProm && ctx.addrTakenLocals.contains nm)
      let ptsLoc := rty.isRef && (teOpt.bind fun te => isLocalNonMemRef ctx te.expr).isSome
      let lv : LocalVarInfo := {
        name := nm, ty := rty, isLVal := true, isMemBacked := isMem
        pointsToLocal := ptsLoc, constexprVal := cval?
      }
      let mut nextCtx := ctx.pushLocal lv
      if let (.ref inner, some te) := (rty.ty, teOpt) then
        if inner.isConst && te.isLVal && !te.ty.stripRef.isConst then
          if let some rootNm := rootLValVarName? te.expr then
            if !isMem || (rootNm.startsWith "this->" && ctx.enclosingThisMayBeNonMem) then
              nextCtx := nextCtx.freezeLocalAlias nm rootNm
      pure (.decl rty nm init', nextCtx)
    | .ctorDecl _ nm _ =>
      throw s!"constructor declaration '{nm}(...)' requires ClassRaii resolution"
    | .assign lv op? rhs =>
      let (lv', lvTy) ← checkLValMutable hooks ctx lv
      let tr ← checkExpr hooks ctx rhs
      if op?.isSome && (scopedEnumInfo? ctx.sym lvTy.ty).isSome then
        throw "compound assignment is disallowed on scoped 'enum class'"
      let ce ← coerceAssignCompat ctx.sym lvTy tr "assignment" none ctx.enclosingClass
      checkValueAssignMoveCopy ctx.sym lvTy op? tr "assignment"
      hooks.checkCopyable ctx lvTy
      pure (.assign lv' op? ce, ctx)
    | .incDec lv isInc =>
      let (lv', lvTy) ← checkLValMutable hooks ctx lv
      if (scopedEnumInfo? ctx.sym lvTy.ty).isSome then
        throw "'++'/'--' is disallowed on scoped 'enum class'"
      pure (.incDec lv' isInc, ctx)
    | .exprStmt e =>
      let te ← checkExpr hooks ctx e
      match te.expr with
      | .call fn isG args => pure (.callStmt [] fn isG args, ctx)
      | other => pure (.exprStmt other, ctx)
    | .callStmt tgts fnPath isG args =>
      let te ← checkExpr hooks ctx (.call fnPath isG args)
      let retTys : List QualType := match te.ty.ty with
        | .void => []
        | .tuple ts => ts
        | _ => [te.ty]
      if !tgts.isEmpty && tgts.length != retTys.length then
        throw (s!"multi-return call arity mismatch: " ++
          s!"{tgts.length} targets for {retTys.length} returns")
      let mut tgts' : List CppCallTarget := []
      let mut nextCtx := ctx
      for (t, rty) in tgts.zip retTys do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          let rdty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings dty
          checkAssignCompat ctx.sym rdty { expr := .var nm, ty := rty } s!"multi-return '{nm}'"
          tgts' := tgts' ++ [.decl rdty nm]
          nextCtx := nextCtx.pushLocal { name := nm, ty := rdty }
        | .lval lv =>
          let (lv', lvTy) ← checkLValMutable hooks ctx lv
          checkAssignCompat ctx.sym lvTy { expr := .var "_", ty := rty } "multi-return assignment"
          tgts' := tgts' ++ [.lval lv']
      match te.expr with
      | .call fn' isG' args' => pure (.callStmt tgts' fn' isG' args', nextCtx)
      | _ => throw "internal error: call statement did not resolve to call"
    | .ifStmt cond thn els? =>
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      let (thn', _) ← checkStmt hooks ctx thn
      let els' ← match els? with
        | some e => let (e', _) ← checkStmt hooks ctx e; pure (some e')
        | none => pure none
      pure (.ifStmt tc.expr thn' els', ctx)
    | .whileStmt cond body =>
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      let (body', _) ← checkStmt hooks ctx body
      pure (.whileStmt tc.expr body', ctx)
    | .doWhileStmt body cond =>
      let (body', _) ← checkStmt hooks ctx body
      let tc0 ← checkExpr hooks ctx cond
      let tc ← (hooks.resolveCondConv ctx tc0).map (·.getD tc0)
      pure (.doWhileStmt body' tc.expr, ctx)
    | .forStmt init? cond? step? body =>
      let (init', forCtx) ← match init? with
        | some i =>
          match i with
          | .block ss =>
            let (ss', c') ← checkStmtList hooks ctx ss
            pure (some (.block ss'), c')
          | _ =>
            let (i', c') ← checkStmt hooks ctx i
            pure (some i', c')
        | none => pure (none, ctx)
      let cond' ← match cond? with
        | some c =>
          let tc0 ← checkExpr hooks forCtx c
          let tc ← (hooks.resolveCondConv forCtx tc0).map (·.getD tc0)
          pure (some tc.expr)
        | none => pure none
      let step' ← match step? with
        | some st =>
          let (st', _) ← checkStmt hooks forCtx st
          pure (some st')
        | none => pure none
      let (body', _) ← checkStmt hooks forCtx body
      pure (.forStmt init' cond' step' body', ctx)
    | .switchStmt scrut arms =>
      let ts ← checkExpr hooks ctx scrut
      let scrutTy := unwrapUnscopedEnum ctx.sym ts.ty.stripRef.ty
      let arms' ← arms.mapM fun arm => do
        let vals' ← arm.vals.mapM fun ce => do
          let tce ← checkExpr hooks ctx ce
          if (scopedEnumInfo? ctx.sym scrutTy).isSome then
            if unwrapUnscopedEnum ctx.sym tce.ty.stripRef.ty != scrutTy then
              throw "switch case label type does not match scoped enum scrutinee"
          let v ← evalCppConstInt ctx.sym ctx.curNs ctx.curUsings ctx.localConstMap tce.expr
          pure (CppExpr.intLit v .none true)
        let (body', _) ← checkStmtList hooks ctx arm.body
        pure { arm with vals := vals', body := body' }
      pure (.switchStmt ts.expr arms', ctx)
    | .breakStmt => pure (.breakStmt, ctx)
    | .continueStmt => pure (.continueStmt, ctx)
    | .retStmt vals =>
      match ctx.retTy.ty with
      | .void =>
        if !vals.isEmpty then throw "void function cannot return a value"
        pure (.retStmt [], ctx)
      | .tuple ts =>
        if vals.length != ts.length then
          throw s!"return tuple arity mismatch: expected {ts.length}, got {vals.length}"
        let tvs ← (vals.zip ts).mapM fun (v, t) => do
          let tv ← checkExpr hooks ctx v
          coerceAssignCompat ctx.sym t tv "return value" none ctx.enclosingClass
        pure (.retStmt tvs, ctx)
      | _ =>
        match vals with
        | [v] =>
          let tv ← checkExpr hooks ctx v
          if ctx.retTy.isRef then
            if let some badNm := isLocalNonMemRef ctx tv.expr then
              throw (s!"returning reference to local variable '{badNm}' " ++
                "would create a dangling reference")
            if isConstTableExpr ctx.sym tv.expr then
              throw "cannot return reference to inline constant table entry"
          let abi? := if ctx.retTy.isRef then some .memPtr else none
          let ce ← coerceAssignCompat ctx.sym ctx.retTy tv "return value" abi? ctx.enclosingClass
          if !ctx.retTy.isAnyRef then
            checkValueInitMoveCopy ctx.sym ctx.retTy tv "return value"
            hooks.checkCopyable ctx ctx.retTy
          pure (.retStmt [ce], ctx)
        | _ => throw s!"expected 1 return value, got {vals.length}"
    | .gotoStmt lbl => pure (.gotoStmt lbl, ctx)
    | .labelStmt lbl inner =>
      let (inner', nextCtx) ← checkStmt hooks ctx inner
      pure (.labelStmt lbl inner', nextCtx)
    | .assumeStmt c =>
      let tc ← checkExpr hooks ctx c
      pure (.assumeStmt tc.expr, ctx)
    | .checkStmt c ln =>
      let tc ← checkExpr hooks ctx c
      pure (.checkStmt tc.expr ln, ctx)
    | .assertStmt c ln =>
      let tc ← checkExpr hooks ctx c
      pure (.assertStmt tc.expr ln, ctx)
    | .staticAssertStmt c msg =>
      let v ← evalCppConstInt ctx.sym ctx.curNs ctx.curUsings ctx.localConstMap c
      if v == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.staticAssertStmt (.intLit 1 .none true) msg, ctx)
    | .rangeFor _ _ _ _ =>
      throw "range-based 'for' requires OverloadStd.expandSugar (Pass 2)"
    | .tryStmt _ _ _ | .tryVoidStmt _ =>
      throw "'TRY'/'TRY_VOID' requires OverloadStd.expandSugar (Pass 2)"
    | .ifConstexprStmt _ _ _ =>
      throw "'if constexpr' requires Cxx17Sugar pruning before Pass 3"
end

/-- Pass 3 entry point: type-check and resolve all function bodies in `unit` bottom-up. -/
def checkAndResolveBodies (hooks : ResolveHooks := {}) (sym : SymbolTable) (unit : CppUnit)
    (promoteScalarAddr : Bool := true) : Except String CppUnit := do
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      match fd.body with
      | none => pure d
      | some body =>
        let curNs := sym.fnEnclosingNs.getD fd.name []
        let curUsings := sym.fnScopeUsings.getD fd.name (sym.activeUsings curNs)
        let addrTaken := collectAddrTakenInStmts sym body
        let mut initLocals : List LocalVarInfo := []
        for idx in [:fd.params.length] do
          let p := fd.params[idx]!
          let some pnm := p.name
            | throw s!"function '{fd.name}' definition requires named parameters"
          let isMem := match p.ty.ty with
            | .ref inner => fnParamRefAbiAt sym fd.name idx inner == .memPtr
            | _ =>
              promoteScalarAddr && isPromotableLocalQualTy sym p.ty && addrTaken.contains pnm
          initLocals := {
            name := pnm, ty := p.ty, isLVal := true, isMemBacked := isMem, isParam := true
          } :: initLocals
        let ctx : CheckCtx := {
          sym, curNs, curUsings, retTy := fd.retTy, locals := initLocals
          addrTakenLocals := addrTaken, promoteScalarAddr
        }
        let (body', _) ← checkStmtList hooks ctx body
        pure (.fnDecl { fd with body := some body' })
    | .constTable td => do
      let ctx : CheckCtx := { sym }
      let len'? ← td.lenExpr.mapM fun e => do
        pure (← checkExpr hooks ctx e).expr
      let init' ← td.init.mapM fun e => do
        pure (← checkExpr hooks ctx e).expr
      pure (.constTable { td with lenExpr := len'?, init := init' })
    | other => pure other
  pure { decls := decls' }

/-! ## Pass 6: Two-Tier Reference Lowering & Pure `C0.TranslationUnit` Emission -/

/-- Lower a resolved `QualType` to its C0 representation (`T&` → `T*`, `const T&` → `T` or `T*`). -/
partial def lowerQualTypeToC0 (sym : SymbolTable) (isReturn : Bool) (qt : QualType) :
    Except String C0Type := do
  match qt.ty with
  | .void => pure .void
  | .bool => pure .bool
  | .int s w => pure (.int s w)
  | .f64 => pure .f64
  | .ptr e => pure (.ptr (← lowerQualTypeToC0 sym false e))
  | .ref inner =>
    let base ← lowerQualTypeToC0 sym false inner
    match refAbiOf sym inner.isConst isReturn inner.ty with
    | .valueReg => pure base
    | .memPtr => pure (.ptr base)
  | .rvalRef _ =>
    throw "rvalue reference 'T &&' requires MoveSem lowering"
  | .array e len? => pure (.array (← lowerQualTypeToC0 sym false e) len?)
  | .structTag [nm] _ | .named [nm] _ =>
    if let some ci := sym.classes.get? nm then
      pure (if ci.isUnion then .unionRef nm else .structRef nm)
    else if let some ei := sym.enums.get? nm then
      lowerQualTypeToC0 sym false ei.baseTy
    else pure (.structRef nm)
  | .unionTag [nm] _ => pure (.unionRef nm)
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => lowerQualTypeToC0 sym false ei.baseTy
    | none => pure .i32
  | .anonAggregate isU flds =>
    let c0Flds ← flds.mapM fun f => do
      pure { name := f.name, ty := ← lowerQualTypeToC0 sym false f.ty, bitWidth := f.bitWidth }
    pure (.anonAggregate isU c0Flds)
  | .tuple ts => pure (.tuple (← ts.mapM (lowerQualTypeToC0 sym false)))
  | .fnPtr _ _ => pure .u32
  | other => throw s!"cannot lower unlowered C++0 type to C0: {repr other}"

private structure LowerRefCtx where
  sym : SymbolTable
  varAbis : List (String × Option RefAbi) := []
  varMemLocals : List (String × Bool) := []
  addrTakenLocals : Std.HashSet String := {}
  retIsMemRef : Bool := false
  retC0Ty : C0Type := .void

private def LowerRefCtx.lookupAbi (c : LowerRefCtx) (nm : String) : Option RefAbi :=
  (c.varAbis.find? (·.1 == nm)).bind (·.2)

private def LowerRefCtx.isMemLocal (c : LowerRefCtx) (nm : String) : Bool :=
  ((c.varMemLocals.find? (·.1 == nm)).map (·.2)).getD false

private def LowerRefCtx.pushVar (c : LowerRefCtx) (nm : String) (abi? : Option RefAbi)
    (isMemLoc : Bool := false) : LowerRefCtx :=
  { c with
    varAbis := (nm, abi?) :: c.varAbis
    varMemLocals := (nm, isMemLoc) :: c.varMemLocals }

private def fnRetIsRef (sym : SymbolTable) (fnName : String) : Bool :=
  match sym.fnByMangled.get? fnName with
  | some fi => fi.retTy.isRef
  | none => false

/-- Lower a `QualType` to C0 when parameter `paramIdx` of function `fnName` uses
alias-aware `fnParamRefAbiAt`. -/
def lowerQualTypeToC0Param (sym : SymbolTable) (fnName : String) (paramIdx : Nat)
    (qt : QualType) : Except String C0Type := do
  match qt.ty with
  | .ref inner =>
    let base ← lowerQualTypeToC0 sym false inner
    match fnParamRefAbiAt sym fnName paramIdx inner with
    | .valueReg => pure base
    | .memPtr => pure (.ptr base)
  | _ => lowerQualTypeToC0 sym false qt

private def fnParamRefAbis (sym : SymbolTable) (fnName : String) : List (Option RefAbi) :=
  match sym.fnByMangled.get? fnName with
  | some fi =>
    (List.range fi.params.length).zip fi.params |>.map fun (idx, p) =>
      match p.ty.ty with
      | .ref inner => some (fnParamRefAbiAt sym fnName idx inner)
      | _ => none
  | none => []

mutual
  private partial def lowerCallRaw (ctx : LowerRefCtx) (fnName : String)
      (args : List CppExpr) : Except String Expr := do
    let abis := fnParamRefAbis ctx.sym fnName
    let mut c0Args : List Expr := []
    for i in [:args.length] do
      let a := args[i]!
      let abi? := abis[i]?.join
      let ca ← match abi? with
        | some .memPtr => lowerRefArg ctx a
        | _ => lowerExprToC0 ctx a
      c0Args := c0Args ++ [ca]
    pure (.call fnName c0Args)

  private partial def lowerRefArg (ctx : LowerRefCtx) (e : CppExpr) : Except String Expr := do
    match e with
    | .var nm =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.var nm)
      | _ =>
        if ctx.isMemLocal nm then pure (.unary .addrOf (.var nm))
        else throw s!"cannot pass non-memory variable '{nm}' by pointer reference"
    | .unary .deref p => lowerExprToC0 ctx p
    | .field (.var nm) fld =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.unary .addrOf (.arrow (.var nm) fld))
      | _ => pure (.unary .addrOf (.field (← lowerExprToC0 ctx (.var nm)) fld))
    | .field base fld =>
      match base with
      | .unary .deref p =>
        pure (.unary .addrOf (.arrow (← lowerExprToC0 ctx p) fld))
      | .call [fn] _ args =>
        if fnRetIsRef ctx.sym fn then
          pure (.unary .addrOf (.arrow (← lowerCallRaw ctx fn args) fld))
        else pure (.unary .addrOf (.field (← lowerExprToC0 ctx base) fld))
      | _ => pure (.unary .addrOf (.field (← lowerExprToC0 ctx base) fld))
    | .arrow p fld =>
      pure (.unary .addrOf (.arrow (← lowerExprToC0 ctx p) fld))
    | .index a i =>
      pure (.unary .addrOf (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i)))
    | .call [fn] _ args =>
      if fnRetIsRef ctx.sym fn then lowerCallRaw ctx fn args
      else throw s!"cannot bind memory reference to non-reference call '{fn}'"
    | other =>
      throw s!"cannot form memory address for reference argument {repr other}"

  private partial def lowerExprToC0 (ctx : LowerRefCtx) (e : CppExpr) : Except String Expr := do
    match e with
    | .intLit v suf isDec => pure (.intLit v suf isDec)
    | .floatLit bits => pure (.floatLit bits)
    | .boolLit b => pure (.boolLit b)
    | .nullptr => pure .null
    | .var nm =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.unary .deref (.var nm))
      | _ => pure (.var nm)
    | .cast ty sub =>
      let c0ty ← lowerQualTypeToC0 ctx.sym false ty
      pure (.cast c0ty (← lowerExprToC0 ctx sub))
    | .staticCast ty sub | .reinterpretCast ty sub =>
      let c0ty ← lowerQualTypeToC0 ctx.sym false ty
      pure (.cast c0ty (← lowerExprToC0 ctx sub))
    | .sizeofTy ty => pure (.sizeofTy (← lowerQualTypeToC0 ctx.sym false ty))
    | .alignofTy ty =>
      let c0ty ← lowerQualTypeToC0 ctx.sym false ty
      let (_, al) ← typeSizeAlign (buildCppLayoutEnv ctx.sym) c0ty
      pure (.intLit (Int.ofNat al) .ull true)
    | .sizeofExpr sub => pure (.sizeofExpr (← lowerExprToC0 ctx sub))
    | .offsetof ty fld => pure (.offsetof (← lowerQualTypeToC0 ctx.sym false ty) fld)
    | .unary .addrOf (.var nm) =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.var nm)
      | _ => pure (.unary .addrOf (.var nm))
    | .unary op sub => pure (.unary op (← lowerExprToC0 ctx sub))
    | .binary op l r => pure (.binary op (← lowerExprToC0 ctx l) (← lowerExprToC0 ctx r))
    | .ternary c t f =>
      pure (.ternary (← lowerExprToC0 ctx c) (← lowerExprToC0 ctx t) (← lowerExprToC0 ctx f))
    | .field (.var nm) fld =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.arrow (.var nm) fld)
      | _ => pure (.field (.var nm) fld)
    | .field (.call [fn] _ args) fld =>
      if fnRetIsRef ctx.sym fn then
        pure (.arrow (← lowerCallRaw ctx fn args) fld)
      else
        pure (.field (← lowerCallRaw ctx fn args) fld)
    | .field base fld => pure (.field (← lowerExprToC0 ctx base) fld)
    | .arrow p fld => pure (.arrow (← lowerExprToC0 ctx p) fld)
    | .index a i => pure (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i))
    | .call [fn] _ args =>
      let raw ← lowerCallRaw ctx fn args
      if fnRetIsRef ctx.sym fn then pure (.unary .deref raw)
      else pure raw
    | other => throw s!"cannot lower unlowered C++0 expression to C0: {repr other}"

  private partial def lowerLValToC0 (ctx : LowerRefCtx) (lv : CppLVal) : Except String LVal := do
    match lv with
    | .var nm =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.deref (.var nm))
      | _ => pure (.var nm)
    | .deref p => pure (.deref (← lowerExprToC0 ctx p))
    | .arrow p fld => pure (.arrow (← lowerExprToC0 ctx p) fld)
    | .index a i => pure (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i))
    | .dot (.var nm) fld =>
      match ctx.lookupAbi nm with
      | some .memPtr => pure (.arrow (.var nm) fld)
      | _ => pure (.dot (.var nm) fld)
    | .dot base fld => pure (.dot (← lowerLValToC0 ctx base) fld)
    | .exprDot (.call [fn] _ args) fld =>
      if fnRetIsRef ctx.sym fn then
        pure (.arrow (← lowerCallRaw ctx fn args) fld)
      else throw s!"cannot assign through field '{fld}' of non-reference call '{fn}'"
    | .exprDot (.unary .deref p) fld =>
      pure (.arrow (← lowerExprToC0 ctx p) fld)
    | .exprDot (.index a i) fld =>
      pure (.dot (.index (← lowerExprToC0 ctx a) (← lowerExprToC0 ctx i)) fld)
    | .exprDot _ fld =>
      throw s!"cannot lower assignment to field '{fld}' of arbitrary expression"

  private partial def stmtHasGotoC0 : Stmt → Bool
    | .gotoStmt _ => true
    | .block ss => ss.any stmtHasGotoC0
    | .ifStmt _ t e? => stmtHasGotoC0 t || (e?.map stmtHasGotoC0 |>.getD false)
    | .whileStmt _ b | .doWhileStmt b _ | .labelStmt _ b => stmtHasGotoC0 b
    | .forStmt i? _ st? b =>
      (i?.map stmtHasGotoC0 |>.getD false) || (st?.map stmtHasGotoC0 |>.getD false) ||
        stmtHasGotoC0 b
    | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasGotoC0
    | _ => false

  private partial def hoistDeclsOutOfLabeledBlock : List Stmt → List Stmt
    | [] => []
    | s :: rest =>
      if stmtHasGotoC0 s then s :: rest
      else
        let hasDirectLabel := rest.any fun | .labelStmt _ _ => true | _ => false
        match s with
        | .decl _ _ _ =>
          if hasDirectLabel then [s, .block (hoistDeclsOutOfLabeledBlock rest)]
          else s :: hoistDeclsOutOfLabeledBlock rest
        | other => other :: hoistDeclsOutOfLabeledBlock rest

  private partial def lowerStmtListToC0 (ctx : LowerRefCtx) (ss : List CppStmt) :
      Except String (List Stmt × LowerRefCtx) := do
    let mut cur := ctx
    let mut out : List Stmt := []
    for s in ss do
      let (cs, next) ← lowerStmtToC0 cur s
      cur := next
      out := out ++ [cs]
    pure (hoistDeclsOutOfLabeledBlock out, cur)

  private partial def isMemBackedExprPass6 (ctx : LowerRefCtx) (e : CppExpr) : Bool :=
    if isConstTableExpr ctx.sym e then false
    else match e with
      | .var nm => ctx.lookupAbi nm == some .memPtr || ctx.isMemLocal nm
      | .unary .deref _ | .arrow _ _ | .index _ _ => true
      | .field b _ => isMemBackedExprPass6 ctx b
      | .call [fn] _ _ => fnRetIsRef ctx.sym fn
      | _ => false

  private partial def lowerStmtToC0 (ctx : LowerRefCtx) (s : CppStmt) :
      Except String (Stmt × LowerRefCtx) := do
    match s with
    | .empty | .usingStmt _ => pure (.empty, ctx)
    | .block ss =>
      let (cs, _) ← lowerStmtListToC0 ctx ss
      pure (.block cs, ctx)
    | .decl ty nm init =>
      let abi? : Option RefAbi := match ty.ty with
        | .ref inner =>
          if !inner.isConst then some .memPtr
          else match init with
            | .expr e =>
              if isMemBackedExprPass6 ctx e then some .memPtr
              else some (refAbiOf ctx.sym true false inner.ty)
            | _ => some (refAbiOf ctx.sym inner.isConst false inner.ty)
        | _ => none
      let c0ty ← match ty.ty, abi? with
        | .ref inner, some .memPtr => pure (.ptr (← lowerQualTypeToC0 ctx.sym false inner))
        | .ref inner, some .valueReg => lowerQualTypeToC0 ctx.sym false inner
        | _, _ => lowerQualTypeToC0 ctx.sym false ty
      let c0Init ← match init with
        | .zeroInit => pure InitVal.zeroInit
        | .expr e =>
          match abi? with
          | some .memPtr => pure (InitVal.expr (← lowerRefArg ctx e))
          | _ => pure (InitVal.expr (← lowerExprToC0 ctx e))
        | .ctorArgs _ => throw s!"unlowered constructor init for '{nm}'"
      let isMemLoc := abi?.isNone &&
        (isMemOnlyStackQualTy ctx.sym ty ||
          (isPromotableLocalQualTy ctx.sym ty && ctx.addrTakenLocals.contains nm))
      pure (.decl c0ty nm c0Init, ctx.pushVar nm abi? isMemLoc)
    | .assign lv op? rhs =>
      pure (.assign (← lowerLValToC0 ctx lv) op? (← lowerExprToC0 ctx rhs), ctx)
    | .incDec lv isInc =>
      pure (.incDec (← lowerLValToC0 ctx lv) isInc, ctx)
    | .exprStmt (.call [fn] _ args) =>
      match ← lowerCallRaw ctx fn args with
      | .call f c0Args => pure (.callStmt [] f c0Args, ctx)
      | _ => throw "internal error lowering call expression statement"
    | .callStmt tgts [fn] _ args =>
      let mut c0Tgts : List CallTarget := []
      let mut next := ctx
      for t in tgts do
        match t with
        | .discard => c0Tgts := c0Tgts ++ [.discard]
        | .decl dty nm =>
          let c0ty ← lowerQualTypeToC0 ctx.sym false dty
          c0Tgts := c0Tgts ++ [.decl c0ty nm]
          next := next.pushVar nm none
        | .lval lv => c0Tgts := c0Tgts ++ [.lval (← lowerLValToC0 ctx lv)]
      match ← lowerCallRaw ctx fn args with
      | .call f c0Args => pure (.callStmt c0Tgts f c0Args, next)
      | _ => throw "internal error lowering call statement"
    | .ifStmt c t e? =>
      let cc ← lowerExprToC0 ctx c
      let (ct, _) ← lowerStmtToC0 ctx t
      let ce? ← match e? with
        | some e => let (ce, _) ← lowerStmtToC0 ctx e; pure (some ce)
        | none => pure none
      pure (.ifStmt cc ct ce?, ctx)
    | .whileStmt c b =>
      let (cb, _) ← lowerStmtToC0 ctx b
      pure (.whileStmt (← lowerExprToC0 ctx c) cb, ctx)
    | .doWhileStmt b c =>
      let (cb, _) ← lowerStmtToC0 ctx b
      pure (.doWhileStmt cb (← lowerExprToC0 ctx c), ctx)
    | .forStmt i? c? st? b =>
      let (ci?, forCtx) ← match i? with
        | some (.block ss) =>
          let (css, fc) ← lowerStmtListToC0 ctx ss
          pure (some (.block css), fc)
        | some i =>
          let (ci, fc) ← lowerStmtToC0 ctx i
          pure (some ci, fc)
        | none => pure (none, ctx)
      let cc? ← c?.mapM (lowerExprToC0 forCtx)
      let cst? ← match st? with
        | some st => let (cst, _) ← lowerStmtToC0 forCtx st; pure (some cst)
        | none => pure none
      let (cb, _) ← lowerStmtToC0 forCtx b
      pure (.forStmt ci? cc? cst? cb, ctx)
    | .switchStmt scrut arms =>
      let cs ← lowerExprToC0 ctx scrut
      let cArms ← arms.mapM fun arm => do
        let vals ← arm.vals.mapM fun
          | .intLit v _ _ => pure v
          | other => throw s!"unevaluated switch case expression {repr other}"
        let (cBody, _) ← lowerStmtListToC0 ctx arm.body
        pure { vals, hasDefault := arm.hasDefault, body := cBody : SwitchArm }
      pure (.switchStmt cs cArms, ctx)
    | .breakStmt => pure (.breakStmt, ctx)
    | .continueStmt => pure (.continueStmt, ctx)
    | .retStmt vals =>
      if ctx.retIsMemRef then
        match vals with
        | [v] =>
          let refE ← lowerRefArg ctx v
          pure (.retStmt [.cast ctx.retC0Ty refE], ctx)
        | _ => throw "reference-returning function must return exactly 1 expression"
      else
        pure (.retStmt (← vals.mapM (lowerExprToC0 ctx)), ctx)
    | .gotoStmt lbl => pure (.gotoStmt lbl, ctx)
    | .labelStmt lbl inner =>
      let (ci, next) ← lowerStmtToC0 ctx inner
      pure (.labelStmt lbl ci, next)
    | .assumeStmt c => pure (.assumeStmt (← lowerExprToC0 ctx c), ctx)
    | .checkStmt c ln => pure (.checkStmt (← lowerExprToC0 ctx c) ln, ctx)
    | .assertStmt c ln => pure (.assertStmt (← lowerExprToC0 ctx c) ln, ctx)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (← lowerExprToC0 ctx c) msg, ctx)
    | other => throw s!"cannot lower unlowered C++0 statement to C0: {repr other}"
end

/-- Pass 6 entry point: lower two-tier references and emit a pure `C0.TranslationUnit`. -/
def lowerRefsAndEmitC0 (sym : SymbolTable) (unit : CppUnit) : Except String TranslationUnit := do
  let mut out : List Decl := []
  for d in unit.decls do
    match d with
    | .pragma p => out := out ++ [.pragma p]
    | .staticAssert c msg =>
      let ce ← lowerExprToC0 { sym } c
      out := out ++ [.staticAssert ce msg]
    | .classDecl cd =>
      if cd.isForwardDecl then continue
      if cd.methods.any (fun m => m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual) ||
         (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal) |>.getD false) ||
         !cd.bases.isEmpty then
        throw (s!"unlowered virtual or inheritance declaration on '{cd.name}' " ++
          "(compileCpp0Core does not run Tier-2 object lowering)")
      let c0Fields ←
        if cd.fields.isEmpty then
          pure [{ name := some "__cpp_empty", ty := C0Type.u8 : FieldDecl }]
        else
          cd.fields.mapM fun f => do
            pure {
              name := f.name, ty := ← lowerQualTypeToC0 sym false f.ty, bitWidth := f.bitWidth
            }
      out := out ++ [.structDef { name := cd.name, isUnion := cd.isUnion, fields := c0Fields }]
    | .fnDecl fd =>
      if fd.qualClass.isSome then
        throw s!"unlowered out-of-line method '{fd.name}' (requires ClassRaii)"
      let retC0 ← lowerQualTypeToC0 sym true fd.retTy
      let mut c0Params : List (C0Type × Option String) := []
      let mut varAbis : List (String × Option RefAbi) := []
      for idx in [:fd.params.length] do
        let p := fd.params[idx]!
        let pt ← lowerQualTypeToC0Param sym fd.name idx p.ty
        c0Params := c0Params ++ [(pt, p.name)]
        if let some nm := p.name then
          let abi? : Option RefAbi := match p.ty.ty with
            | .ref inner => some (fnParamRefAbiAt sym fd.name idx inner)
            | _ => none
          varAbis := (nm, abi?) :: varAbis
      match fd.body with
      | none =>
        out := out ++ [.fnDecl { retTy := retC0, name := fd.name, params := c0Params }]
      | some body =>
        let namedParams ← c0Params.mapM fun (t, nm?) => do
          match nm? with
          | some nm => pure (t, nm)
          | none => throw s!"function '{fd.name}' definition requires named parameters"
        let addrTaken := collectAddrTakenInStmts sym body false
        let varMemLocals := fd.params.filterMap fun p =>
          p.name.map fun nm =>
            (nm, !p.ty.isAnyRef && isPromotableLocalQualTy sym p.ty && addrTaken.contains nm)
        let rctx : LowerRefCtx := {
          sym, varAbis, varMemLocals, addrTakenLocals := addrTaken
          retIsMemRef := fd.retTy.isRef, retC0Ty := retC0
        }
        let (c0Body, _) ← lowerStmtListToC0 rctx body
        let mut upstreamLoc : Option String := none
        let mut upstreamFn : Option String := none
        let mut isFidelity := false
        let mut isExtension := false
        let mut boundedReasons : List String := []
        for p in fd.pragmas do
          match p with
          | .upstream loc fn? =>
            upstreamLoc := some loc
            upstreamFn := fn?.orElse (fun () => some fd.name)
          | .fidelity => isFidelity := true
          | .extension => isExtension := true
          | .bounded r => boundedReasons := boundedReasons ++ [r]
        let effInline := fd.isInline && fd.inlineAttr != .noinline && fd.inlineAttr != .cold
        out := out ++ [.fnDef {
          isStatic := fd.isStatic, isInline := effInline, retTy := retC0
          name := fd.name, params := namedParams, body := c0Body
          upstreamLoc, upstreamFn, isFidelity, isExtension, boundedReasons
        }]
    | .constTable td =>
      let elemC0 ← lowerQualTypeToC0 sym false td.elemTy
      let lenC0? ← td.lenExpr.mapM (lowerExprToC0 { sym })
      let initC0 ← match td.strInit with
        | some s => pure (ConstTableInit.strLit s)
        | none => pure (ConstTableInit.exprs (← td.init.mapM (lowerExprToC0 { sym })))
      out := out ++ [.constTable {
        elemTy := elemC0, name := td.name, lenExpr := lenC0?, init := initC0
      }]
    | _ => pure ()
  pure { decls := out, callTables := sym.callTables }

/-- Core PR-CPP-1 end-to-end compilation pipeline (Pass 0 → Pass 1 → Pass 3 → Pass 6). -/
def compileCpp0Core (src : String) (headers : Std.HashMap String String := {})
    (hooks : ResolveHooks := {}) : Except String TranslationUnit := do
  let unit0 ← parseCpp0 src headers
  let (unit1, sym0) ← resolveNamespacesAndCollect unit0
  let sym := populateAliasReinterpretInfo sym0 unit1
  let unit3 ← checkAndResolveBodies hooks sym unit1 (promoteScalarAddr := false)
  lowerRefsAndEmitC0 sym unit3

end LeanQbe.T.Frontend.C0.Cpp
