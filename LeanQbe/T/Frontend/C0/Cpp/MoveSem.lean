/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaii
public import LeanQbe.T.Frontend.C0.Cpp.OverloadStd
public import LeanQbe.T.Frontend.C0.Cpp.MoveSemHelpers
public import LeanQbe.T.Frontend.C0.Cpp.CopySem
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# Strictly Additive C++0 Move Semantics & Static Linear Ownership (`MoveSem`)

Implements Item 2 (`T &&`, `std::move`, move-only classes, and compile-time linear ownership):
* `collectMoveSemantics`: merges out-of-line `operator=`, classifies move constructors
  `T(T && other)`, move assignment `T & operator=(T && other)`, `= delete` copy constructors /
  copy assignment, and implicit memberwise move semantics on aggregates with move-only fields.
* `moveHooks : ResolveHooks`: types `std::move(x)` (`CppExpr.stdMove`), rejects lvalue copying
  and copy-assignment of move-only types, and supports return-by-move (`return std::move(p);`
  and NRVO `return p;`).
* `lowerMovesPreRaii` + `pruneMovedDtors`: lowers `T &&`, move constructors, and move assignment
  to pure Extended C0 (zero IR changes!), suppressing RAII destructors on statically moved-from
  locals and guarding destructors on conditionally moved-from locals.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Move-Constructor & Move-Assignment Collection (`collectMoveSemantics`) -/

/-- Merge out-of-line `Cls::operator=` definitions and compute `hasMoveCtor`, `hasMoveAssign`,
`isMoveOnly`, and `hasDeletedCopyAssign` across all classes in `sym`. -/
def collectMoveSemantics (unit0 : CppUnit) (sym0 : SymbolTable) :
    Except String (CppUnit × SymbolTable × MoveTable) := do
  let mut clsMap : Std.HashMap String ClassDecl := {}
  for d in unit0.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        let cd' ← resolveAssignOpsInCls sym0 cd
        clsMap := clsMap.insert cd.name cd'
  for d in unit0.decls do
    if let .outOfLineAssignOp [clsCanon] ool := d then
      let some cd := clsMap.get? clsCanon
        | throw s!"unknown class '{clsCanon}' in out-of-line operator="
      let idx? := cd.assignOps.findIdx? fun a => a.param.ty == ool.param.ty
      let some idx := idx?
        | throw s!"out-of-line '{clsCanon}::operator=' matches no in-class declaration"
      let orig := cd.assignOps[idx]!
      if orig.isDeleted then
        throw s!"cannot define deleted 'operator=' of '{clsCanon}'"
      if orig.body.isSome && ool.body.isSome then
        throw s!"duplicate definition of '{clsCanon}::operator='"
      let merged : AssignOpDecl := {
        orig with
        param := { orig.param with name := ool.param.name.orElse (fun () => orig.param.name) }
        body := ool.body.orElse (fun () => orig.body)
        isInline := true
      }
      clsMap := clsMap.insert clsCanon { cd with assignOps := cd.assignOps.set idx merged }

  let mut classList : List ClassDecl := []
  for d in unit0.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        let cd' := clsMap.getD cd.name cd
        let ci0? := sym0.classes.get? cd'.name
        let canUserCopy := ci0?.any fun ci =>
          (ci.kind matches .regHandle _) && ci.needsDtor &&
            cd'.ctors.any (isUserCopyCtorDecl cd'.name)
        for aop in cd'.assignOps do
          if isCopyAssignParam sym0 cd'.name aop.param then
            if !aop.isDeleted && !aop.isDefaulted then
              if !aop.param.ty.isRef then
                throw (s!"by-value copy assignment '{cd'.name}::operator=" ++
                  s!"({ppQualType aop.param.ty})' is unsupported in C++0 " ++
                  s!"(use 'operator=(const {cd'.name} &)')")
              else if !canUserCopy then
                throw (s!"user-defined copy assignment '{cd'.name}::operator=' is unsupported " ++
                  s!"in C++0 (use '= default', '= delete', or 'operator=({cd'.name} &&)')")
              else if aop.body.isNone then
                throw (s!"copy assignment '{cd'.name}::operator=(const {cd'.name} &)' " ++
                  "is declared without a definition")
          else if isMoveAssignParam sym0 cd'.name aop.param then
            if !aop.isDeleted && !aop.isDefaulted && aop.body.isNone then
              throw (s!"move assignment '{cd'.name}::operator=({cd'.name} &&)' " ++
                "is declared without a definition")
          else if !aop.isDeleted then
            throw (s!"custom assignment operator '{cd'.name}::operator=" ++
              s!"({ppQualType aop.param.ty})' is unsupported in C++0")
        for c in cd'.ctors do
          if isMoveCtorSig sym0 cd'.name c.params then
            if !c.isDeleted && !c.isDefaulted && c.body.isNone then
              throw (s!"move constructor '{cd'.name}({cd'.name} &&)' " ++
                "is declared without a definition")
        classList := classList ++ [cd']

  -- Sort classes by inheritance depth so base classes settle before derived classes.
  let sortedClasses := (classList.toArray.qsort fun a b =>
    let da := ((sym0.classes.get? a.name).map (·.ancestors.length)).getD 0
    let db := ((sym0.classes.get? b.name).map (·.ancestors.length)).getD 0
    da < db).toList

  -- Fixpoint over subobject fields to propagate `isMoveOnly` / `hasMoveCtor` / `hasMoveAssign`
  let mut sym := sym0
  let mut delMoveCtorSet : Std.HashSet String := {}
  let mut delMoveAssignSet : Std.HashSet String := {}
  let rounds := sortedClasses.length + 2
  for _ in [:rounds] do
    let mut changed := false
    for cd in sortedClasses do
      let some ci := sym.classes.get? cd.name | continue
      let expMoveCtor? := cd.ctors.find? fun c => isMoveCtorSig sym cd.name c.params
      let expCopyCtor? := cd.ctors.find? fun c => isCopyCtorSig cd.name c.params
      let expMoveAssign? := cd.assignOps.find? fun a => isMoveAssignParam sym cd.name a.param
      let expCopyAssign? := cd.assignOps.find? fun a => isCopyAssignParam sym cd.name a.param

      let anyFieldMoveOnly := ci.fields.any fun f =>
        match classNameOfQualType? sym (unwrapArrayElem f.ty) with
        | some sub => (sym.classes.get? sub).any (·.isMoveOnly)
        | none => false
      let anyFieldHasMove := ci.fields.any fun f =>
        match classNameOfQualType? sym (unwrapArrayElem f.ty) with
        | some sub => (sym.classes.get? sub).any (·.hasMoveCtor)
        | none => false
      let allFieldsCanMoveCtor := ci.fields.all fun f =>
        match classNameOfQualType? sym f.ty with
        | some sub =>
          (sym.classes.get? sub).all fun sci =>
            !delMoveCtorSet.contains sub && !hasDeletedMoveCtor sym sub sci &&
            !(f.ty.isConst && (sci.isMoveOnly || sci.needsDtor)) &&
            (!sci.isMoveOnly || sci.hasMoveCtor) && (!sci.needsDtor || sci.hasMoveCtor)
        | none => !(f.ty.ty matches .array _ _)
      let allFieldsCanMoveAssign := ci.fields.all fun f =>
        if f.ty.isConst then false
        else match classNameOfQualType? sym f.ty with
          | some sub =>
            (sym.classes.get? sub).all fun sci =>
              !delMoveAssignSet.contains sub &&
              (!sci.isMoveOnly || sci.hasMoveAssign) && (!sci.needsDtor || sci.hasMoveAssign)
          | none => !(f.ty.ty matches .array _ _)
      let allFieldsCanCopyAssign := ci.fields.all fun f =>
        if f.ty.isConst then false
        else match classNameOfQualType? sym (unwrapArrayElem f.ty) with
          | some sub =>
            (sym.classes.get? sub).all fun sci =>
              !sci.isMoveOnly && !sci.needsDtor && !sci.hasDeletedCopyAssign
          | none => true

      let hasMoveCtor : Bool :=
        match expMoveCtor? with
        | some mc => !mc.isDeleted && (!mc.isDefaulted || allFieldsCanMoveCtor)
        | none =>
          !ci.hasUserDtor && allFieldsCanMoveCtor && (anyFieldMoveOnly || anyFieldHasMove)

      let hasMoveAssign : Bool :=
        match expMoveAssign? with
        | some ma => !ma.isDeleted && (!ma.isDefaulted || allFieldsCanMoveAssign)
        | none =>
          !ci.hasUserDtor && expMoveCtor?.isNone && allFieldsCanMoveAssign &&
          (anyFieldMoveOnly || anyFieldHasMove)

      let isDelMc : Bool :=
        expMoveCtor?.any fun mc => mc.isDeleted || (mc.isDefaulted && !allFieldsCanMoveCtor)
      let isDelMa : Bool :=
        expMoveAssign?.any fun ma => ma.isDeleted || (ma.isDefaulted && !allFieldsCanMoveAssign)

      let isRegRaii := (ci.kind matches .regHandle _) && ci.needsDtor
      let transparentBaseCi? : Option ClassInfo :=
        if isRegRaii then
          match ci.fields with
          | [bf] =>
            if bf.name == "__base" then
              (classNameOfQualType? sym bf.ty).bind sym.classes.get?
            else none
          | _ => none
        else none
      let noUserMove := expMoveCtor?.isNone && expMoveAssign?.isNone
      let copyCtorFromBase : Bool :=
        (transparentBaseCi?.any (·.hasCopyCtor)) &&
        match expCopyCtor? with
        | some cc => cc.isDefaulted
        | none => !ci.hasUserDtor && noUserMove
      let hasCopyCtor : Bool :=
        isRegRaii && ((expCopyCtor?.any (isUserCopyCtorDecl cd.name)) || copyCtorFromBase)
      let copyAssignFromBase : Bool :=
        (transparentBaseCi?.any (·.hasCopyAssign)) &&
        match expCopyAssign? with
        | some ca => ca.isDefaulted
        | none => !ci.hasUserDtor && noUserMove
      let hasCopyAssign : Bool :=
        hasCopyCtor && ((expCopyAssign?.any (isUserCopyAssignDecl sym cd.name)) ||
          copyAssignFromBase)
      let copyCtorMangled : Option String :=
        if hasCopyCtor then some s!"{cd.name}__copy_ctor__val" else none
      let copyAssignMangled : Option String :=
        if hasCopyAssign then some s!"{cd.name}__copy_assign__val" else none
      let delCopyCtor : Bool :=
        (expCopyCtor?.any (·.isDeleted)) ||
        (!hasCopyCtor && expCopyCtor?.isNone &&
          (expMoveCtor?.isSome || expMoveAssign?.isSome || anyFieldMoveOnly || ci.needsDtor))
      let delCopyAssign : Bool :=
        (expCopyAssign?.any fun ca =>
          ca.isDeleted ||
            (ca.isDefaulted && !copyAssignFromBase &&
              (ci.needsDtor || !allFieldsCanCopyAssign))) ||
        (!hasCopyAssign && expCopyAssign?.isNone &&
          (expMoveCtor?.isSome || expMoveAssign?.isSome || anyFieldMoveOnly || ci.needsDtor))
      let isMoveOnly := delCopyCtor || delCopyAssign

      if hasMoveCtor != ci.hasMoveCtor || hasMoveAssign != ci.hasMoveAssign ||
         hasCopyCtor != ci.hasCopyCtor || hasCopyAssign != ci.hasCopyAssign ||
         isMoveOnly != ci.isMoveOnly || delCopyAssign != ci.hasDeletedCopyAssign ||
         isDelMc != delMoveCtorSet.contains cd.name ||
         isDelMa != delMoveAssignSet.contains cd.name then
        changed := true
        if isDelMc then delMoveCtorSet := delMoveCtorSet.insert cd.name
        else delMoveCtorSet := delMoveCtorSet.erase cd.name
        if isDelMa then delMoveAssignSet := delMoveAssignSet.insert cd.name
        else delMoveAssignSet := delMoveAssignSet.erase cd.name
        let ci' := {
          ci with
          hasMoveCtor, hasMoveAssign, hasCopyCtor, hasCopyAssign
          copyCtorMangled, copyAssignMangled
          isMoveOnly, hasDeletedCopyAssign := delCopyAssign
        }
        sym := { sym with classes := sym.classes.insert cd.name ci' }
    if !changed then break

  -- Mark implicitly-deleted `= default` move ctors as `isDeleted := true` in both `sym` and AST,
  -- and normalize valid `= default` move ctors so unnamed `C(C &&) = default;` passes Pass 3.
  let mut updatedClsMap : Std.HashMap String ClassDecl := clsMap
  for cd in classList do
    let isDel := delMoveCtorSet.contains cd.name
    let cd' := {
      cd with
      ctors := cd.ctors.map fun c =>
        if isMoveCtorSig sym cd.name c.params then
          if isDel then { c with isDeleted := true, body := none }
          else if c.isDefaulted then { c with body := none }
          else c
        else c
    }
    updatedClsMap := updatedClsMap.insert cd.name cd'
    if isDel then
      if let some ci := sym.classes.get? cd.name then
        let ctors' := ci.ctors.map fun c =>
          if isMoveCtorSig sym cd.name c.params then { c with isDeleted := true } else c
        sym := { sym with classes := sym.classes.insert cd.name { ci with ctors := ctors' } }

  let mut outDecls : List CppDecl := []
  let mut finalClasses : List ClassDecl := []
  for d in unit0.decls do
    match d with
    | .classDecl cd =>
      if cd.isForwardDecl then outDecls := outDecls ++ [d]
      else
        let cd' := updatedClsMap.getD cd.name cd
        finalClasses := finalClasses ++ [cd']
        outDecls := outDecls ++ [.classDecl cd']
    | .outOfLineAssignOp _ _ => pure ()
    | other => outDecls := outDecls ++ [other]

  let mut specs : Std.HashMap String ClassMoveSpec := {}
  let mut fieldDefs : Std.HashMap String (List (String × CppExpr)) := {}
  for cd in finalClasses do
    if !cd.fieldDefaults.isEmpty then
      fieldDefs := fieldDefs.insert cd.name cd.fieldDefaults
    let some ci := sym.classes.get? cd.name | continue
    if ci.hasMoveCtor || ci.hasMoveAssign then
      let expMc? := cd.ctors.find? fun c => isMoveCtorSig sym cd.name c.params && !c.isDeleted
      let mcInfo? := ci.ctors.find? fun c => isMoveCtorSig sym cd.name c.params && !c.isDeleted
      let expMa? := cd.assignOps.find? fun a =>
        isMoveAssignParam sym cd.name a.param && !a.isDeleted &&
        (!a.isDefaulted || ci.hasMoveAssign)
      specs := specs.insert cd.name {
        clsCanon := cd.name
        moveCtorMangled := mcInfo?.map (·.mangledName)
        moveCtorDecl := expMc?
        moveAssignDecl := expMa?
        isDefaultMoveCtor := expMc?.all (·.isDefaulted)
        isDefaultMoveAssign := expMa?.all (·.isDefaulted)
      }
  let mt : MoveTable := {
    specs
    deletedMoveCtor := delMoveCtorSet
    deletedMoveAssign := delMoveAssignSet
    fieldDefaults := fieldDefs
  }
  pure ({ decls := outDecls }, sym, mt)

/-! ## 2. Pass-3 `moveHooks : ResolveHooks` -/

private def checkMoveOrCopyInit (sym : SymbolTable) (rty : QualType) (src : TypedExpr)
    (ctxDesc : String) : Except String Unit := do
  if rty.isAnyRef then return ()
  let some clsCanon := classNameOfQualType? sym rty | return ()
  let some ci := sym.classes.get? clsCanon | return ()
  if !canonTypeEq sym rty.ty src.ty.stripRef.ty then
    throw s!"{ctxDesc}: expected '{ppQualType rty}', got '{ppQualType src.ty}'"
  if (src.expr matches .ternary _ _ _) && ci.isMoveSensitive && !isCopyableRaiiRegHandle ci then
    throw (s!"ternary '?:' on move-only/RAII class '{clsCanon}' is unsupported " ++
      "(use an if/else statement)")
  if src.isLVal then
    if ci.isMoveOnly && !isCopyableRaiiRegHandle ci then
      throw (s!"{ctxDesc}: cannot copy move-only type '{ppQualType rty}' " ++
        "(copy constructor is deleted; use std::move(...))")
  else if !isCopyableRaiiRegHandle ci || ci.hasMoveCtor then
    if (ci.isMoveOnly || ci.hasMoveCtor) && src.ty.stripRef.isConst &&
        !isCopyableRaiiRegHandle ci then
      throw s!"{ctxDesc}: cannot move from const '{ppQualType src.ty}'"
    if hasDeletedMoveCtor sym clsCanon ci && !isCopyableRaiiRegHandle ci then
      throw s!"{ctxDesc}: move constructor of '{clsCanon}' is deleted"
    if ci.isMoveOnly && !ci.hasMoveCtor && !isCopyableRaiiRegHandle ci then
      throw s!"{ctxDesc}: class '{clsCanon}' has deleted copy and no move constructor"

/-- Pass-3 `ResolveHooks` for `std::move`, move-only variable initializations, move assignments,
and return-by-move (`return std::move(p);` and NRVO `return p;`). -/
def moveHooks : ResolveHooks := {
  resolveSpecialExpr := fun ctx chk e => do
    match e with
    | .stdMove innerRaw =>
      let peeled := peelStdMove innerRaw
      let ti ← chk ctx peeled
      ctx.checkNotFrozenExpr ti.expr
      let base := ti.ty.stripRef
      if base.ty == .void then
        throw "std::move cannot be applied to 'void' expression"
      pure (some {
        expr := .stdMove ti.expr
        ty := base
        isLVal := false
        isMemBacked := false
        fromConstPtrInt := ti.fromConstPtrInt
      })
    | _ => pure none

  resolveSpecialStmt := fun ctx chk s => do
    match s with
    | .autoDecl declTy nm (.stdMove innerRaw) =>
      -- Non-consuming `const auto & r = std::move(...(h));` binds directly to `h` (freezing `h`!)
      let peeled := peelStdMove innerRaw
      if let .ref inner := declTy.ty then
        if inner.isConst && inner.ty == .auto then
          let ti ← chk ctx peeled
          let iv := ti.ty.stripRef
          if !isStdSroaQualTy iv then
            let refTy := QualType.plain (.ref { ty := iv.ty, isConst := true })
            let abi :=
              if localConstRefIsMemBacked ctx.sym ti.expr ti.isMemBacked then RefAbi.memPtr
              else refAbiOf ctx.sym true false iv.ty
            let ce ← coerceAssignCompat ctx.sym refTy ti
              s!"initialization of '{nm}'" (some abi) ctx.enclosingClass
            let lv : LocalVarInfo := {
              name := nm, ty := refTy, isLVal := true, isMemBacked := (abi == .memPtr)
            }
            return some (.decl refTy nm (.expr ce), [lv])
      let ti ← chk ctx (.stdMove peeled)
      if !declTy.isAnyRef then
        let base := ti.ty.stripRef
        if let some clsCanon := classNameOfQualType? ctx.sym base then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor || hasDeletedMoveCtor ctx.sym clsCanon ci then
              let deduced : QualType := { ty := base.ty, isConst := declTy.isConst }
              checkMoveOrCopyInit ctx.sym deduced ti s!"initialization of '{nm}'"
              checkMoveDtorAccessible ctx clsCanon
              let isMem := ci.kind == .memOnly || ctx.addrTakenLocals.contains nm
              let lv : LocalVarInfo := {
                name := nm, ty := deduced, isLVal := true, isMemBacked := isMem
              }
              return some (.decl deduced nm (.expr ti.expr), [lv])
      pure none
    | .autoDecl declTy nm initRaw =>
      let ti ← chk ctx initRaw
      if !declTy.isAnyRef then
        let base := ti.ty.stripRef
        if let some clsCanon := classNameOfQualType? ctx.sym base then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor || hasDeletedMoveCtor ctx.sym clsCanon ci then
              let deduced : QualType := { ty := base.ty, isConst := declTy.isConst }
              checkMoveOrCopyInit ctx.sym deduced ti s!"initialization of '{nm}'"
              checkMoveDtorAccessible ctx clsCanon
              let isMem := ci.kind == .memOnly || ctx.addrTakenLocals.contains nm
              let lv : LocalVarInfo := {
                name := nm, ty := deduced, isLVal := true, isMemBacked := isMem
              }
              return some (.decl deduced nm (.expr ti.expr), [lv])
      pure none
    | .decl rawTy nm (.expr (.stdMove innerRaw)) =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawTy
      let peeled := peelStdMove innerRaw
      -- Non-consuming `const T & r = std::move(...(h));` binds directly to `h` (freezing `h`!)
      if let .ref inner := rty.ty then
        if inner.isConst && !isStdSroaQualTy inner then
          let ti ← chk ctx peeled
          let abi :=
            if localConstRefIsMemBacked ctx.sym ti.expr ti.isMemBacked then RefAbi.memPtr
            else refAbiOf ctx.sym true false inner.ty
          let ce ← coerceAssignCompat ctx.sym rty ti
            s!"initialization of '{nm}'" (some abi) ctx.enclosingClass
          let lv : LocalVarInfo := {
            name := nm, ty := rty, isLVal := true, isMemBacked := (abi == .memPtr)
          }
          return some (.decl rty nm (.expr ce), [lv])
      if !rty.isAnyRef then
        if let some clsCanon := classNameOfQualType? ctx.sym rty then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor || hasDeletedMoveCtor ctx.sym clsCanon ci then
              let ti ← chk ctx (.stdMove peeled)
              checkMoveOrCopyInit ctx.sym rty ti s!"initialization of '{nm}'"
              checkMoveDtorAccessible ctx clsCanon
              let isMem := ci.kind == .memOnly || ctx.addrTakenLocals.contains nm
              let lv : LocalVarInfo := {
                name := nm, ty := rty, isLVal := true, isMemBacked := isMem
              }
              return some (.decl rty nm (.expr ti.expr), [lv])
      pure none
    | .decl rawTy nm (.expr initRaw) =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawTy
      if !rty.isAnyRef then
        if let some clsCanon := classNameOfQualType? ctx.sym rty then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor || hasDeletedMoveCtor ctx.sym clsCanon ci then
              let ti ← chk ctx initRaw
              checkMoveOrCopyInit ctx.sym rty ti s!"initialization of '{nm}'"
              checkMoveDtorAccessible ctx clsCanon
              let isMem := ci.kind == .memOnly || ctx.addrTakenLocals.contains nm
              let lv : LocalVarInfo := {
                name := nm, ty := rty, isLVal := true, isMemBacked := isMem
              }
              return some (.decl rty nm (.expr ti.expr), [lv])
      pure none
    | .ctorDecl rawTy nm [argRaw] =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawTy
      if !rty.isAnyRef then
        if let some clsCanon := classNameOfQualType? ctx.sym rty then
          if let some ci := ctx.sym.classes.get? clsCanon then
            let hasExplicitMoveCtor := ci.ctors.any fun c => isMoveCtorSig ctx.sym clsCanon c.params
            if ci.hasMoveCtor && !hasExplicitMoveCtor then
              let ta ← chk ctx argRaw
              if canonTypeEq ctx.sym rty.ty ta.ty.stripRef.ty then
                checkMoveOrCopyInit ctx.sym rty ta s!"construction of '{nm}'"
                checkMoveDtorAccessible ctx clsCanon
                let isMem := ci.kind == .memOnly || ctx.addrTakenLocals.contains nm
                let lv : LocalVarInfo := {
                  name := nm, ty := rty, isLVal := true, isMemBacked := isMem
                }
                return some (.decl rty nm (.expr ta.expr), [lv])
      pure none
    | .assign (.var nm) op? rhsRaw =>
      if rhsRaw == .nullptr then return none
      if let some loc := ctx.lookupLocal nm then
        let lvBase := loc.ty.stripRef
        if let some clsCanon := classNameOfQualType? ctx.sym lvBase then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveAssign || ci.hasDeletedCopyAssign ||
                isCopyAssignableRaiiRegHandle ci then
              ctx.checkNotFrozenVar nm
              if loc.ty.isConst || (loc.ty.isAnyRef && lvBase.isConst) then
                throw s!"cannot modify const variable '{nm}'"
              if op?.isSome then
                throw s!"compound assignment is disallowed on '{clsCanon}'"
              let tr ← chk ctx rhsRaw
              if !canonTypeEq ctx.sym lvBase.ty tr.ty.stripRef.ty then
                throw (s!"assignment to '{nm}': expected '{ppQualType lvBase}', " ++
                  s!"got '{ppQualType tr.ty}'")
              if tr.isLVal then
                if !isCopyAssignableRaiiRegHandle ci &&
                    (ci.isMoveOnly || ci.hasDeletedCopyAssign) then
                  throw (s!"cannot copy-assign move-only type '{ppQualType lvBase}' " ++
                    "(copy assignment is deleted; use std::move(...))")
              else if !isCopyAssignableRaiiRegHandle ci then
                if (ci.isMoveOnly || ci.hasMoveAssign) && tr.ty.stripRef.isConst then
                  throw s!"cannot move-assign from const '{ppQualType tr.ty}'"
                if ci.isMoveOnly && !ci.hasMoveAssign then
                  throw s!"move assignment is deleted or unavailable for '{clsCanon}'"
              return some (.assign (.var nm) none tr.expr, [])
      pure none
    | .assign (.dot (.var baseNm) fld) op? rhsRaw =>
      if let some loc := ctx.lookupLocal baseNm then
        if !loc.ty.isConst && !(loc.ty.isAnyRef && loc.ty.stripRef.isConst) then
          if let some ownerCls := classNameOfQualType? ctx.sym loc.ty.stripRef then
            if let some ownerCi := ctx.sym.classes.get? ownerCls then
              if let some fi := ownerCi.fields.find? (·.name == fld) then
                if !fi.ty.isConst then
                  if let some subCls := classNameOfQualType? ctx.sym fi.ty then
                    if let some subCi := ctx.sym.classes.get? subCls then
                      if subCi.isMoveOnly || subCi.hasMoveAssign ||
                         subCi.hasDeletedCopyAssign || isCopyAssignableRaiiRegHandle subCi then
                        ctx.checkNotFrozenVar baseNm
                        checkMemberAccess ctx.sym ctx.enclosingClass ownerCls fi.access
                          s!"field '{ownerCls}::{fld}'"
                        if op?.isSome then
                          throw s!"compound assignment is disallowed on '{subCls}'"
                        let tr ← chk ctx rhsRaw
                        if !canonTypeEq ctx.sym fi.ty.ty tr.ty.stripRef.ty then
                          throw (s!"assignment to '{baseNm}.{fld}': expected " ++
                            s!"'{ppQualType fi.ty}', got '{ppQualType tr.ty}'")
                        if tr.isLVal then
                          if !isCopyAssignableRaiiRegHandle subCi &&
                              (subCi.isMoveOnly || subCi.hasDeletedCopyAssign) then
                            throw (s!"cannot copy-assign move-only field '{fld}' of type " ++
                              s!"'{ppQualType fi.ty}' (use std::move(...))")
                        else if !isCopyAssignableRaiiRegHandle subCi then
                          if (subCi.isMoveOnly || subCi.hasMoveAssign) &&
                             tr.ty.stripRef.isConst then
                            throw s!"cannot move-assign from const '{ppQualType tr.ty}'"
                          if subCi.isMoveOnly && !subCi.hasMoveAssign then
                            throw s!"move assignment is deleted or unavailable for '{subCls}'"
                        return some (.assign (.dot (.var baseNm) fld) none tr.expr, [])
      pure none
    | .retStmt [vRaw] =>
      if ctx.retTy.isRValRef then
        let inner := ctx.retTy.stripRef
        if let some clsCanon := classNameOfQualType? ctx.sym inner then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.kind == .memOnly then
              throw s!"cannot return non-SROA class '{clsCanon}' as rvalue reference"
            if inner.isConst &&
               (ci.isMoveOnly || ci.needsDtor || ci.hasMoveCtor ||
                hasDeletedMoveCtor ctx.sym clsCanon ci) then
              throw s!"cannot return 'const {clsCanon} &&' for move-only/RAII class"
            if hasDeletedMoveCtor ctx.sym clsCanon ci ||
               ((ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveCtor) then
              throw (s!"return value: cannot move class '{clsCanon}' " ++
                "(move constructor is deleted or unavailable)")
      if !ctx.retTy.isAnyRef then
        if let some clsCanon := classNameOfQualType? ctx.sym ctx.retTy then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor || hasDeletedMoveCtor ctx.sym clsCanon ci then
              let tv ← chk ctx vRaw
              if !canonTypeEq ctx.sym ctx.retTy.ty tv.ty.stripRef.ty then
                throw (s!"return value: expected '{ppQualType ctx.retTy}', " ++
                  s!"got '{ppQualType tv.ty}'")
              -- Implicit NRVO move on `return local_var;` of a non-const value/rvalRef local
              if tv.isLVal then
                match tv.expr with
                | .var nm =>
                  match ctx.lookupLocal nm with
                  | some loc =>
                    if !loc.ty.isRef && !loc.ty.isConst && !loc.ty.stripRef.isConst then
                      if ci.hasMoveCtor then
                        if hasDeletedMoveCtor ctx.sym clsCanon ci then
                          throw s!"return value: move constructor of '{clsCanon}' is deleted"
                        return some (.retStmt [.stdMove (.var nm)], [])
                      else if !isCopyableRaiiRegHandle ci then
                        if hasDeletedMoveCtor ctx.sym clsCanon ci then
                          throw s!"return value: move constructor of '{clsCanon}' is deleted"
                        return some (.retStmt [.stdMove (.var nm)], [])
                  | none => pure ()
                | _ => pure ()
                if ci.isMoveOnly && !isCopyableRaiiRegHandle ci then
                  throw (s!"cannot return lvalue of move-only type '{ppQualType ctx.retTy}' " ++
                    "by copy (use std::move on an owned local variable)")
              else if !isCopyableRaiiRegHandle ci then
                if (ci.isMoveOnly || ci.hasMoveCtor) && tv.ty.stripRef.isConst then
                  throw s!"cannot move-return const '{ppQualType tv.ty}'"
                if hasDeletedMoveCtor ctx.sym clsCanon ci then
                  throw s!"return value: move constructor of '{clsCanon}' is deleted"
                if ci.isMoveOnly && !ci.hasMoveCtor then
                  throw (s!"return value: class '{clsCanon}' has deleted copy and " ++
                    "no move constructor")
              return some (.retStmt [tv.expr], [])
      pure none
    | .retStmt _ =>
      -- [P0-13]: Fail-closed on multi-return tuples carrying move-only/RAII/`&&` classes
      if let .tuple ts := ctx.retTy.ty then
        for t in ts do
          if t.isRValRef then
            throw s!"multi-return tuple cannot contain rvalue reference '{ppQualType t}'"
          if !t.isAnyRef then
            if let some clsCanon := classNameOfQualType? ctx.sym t then
              if let some ci := ctx.sym.classes.get? clsCanon then
                if ci.isMoveOnly || ci.needsDtor || ci.hasMoveCtor ||
                   hasDeletedMoveCtor ctx.sym clsCanon ci || ci.kind == .memOnly then
                  throw (s!"multi-return tuple cannot return move-only/RAII class '{clsCanon}' " ++
                    "by value (return a struct or use output parameters)")
      pure none
    | _ => pure none
}

/-! ## 3. Typechecking `AssignOpDecl` Bodies & Pre-RAII Move Lowering (`checkAndLowerMoves`) -/

/-- Check all user-written `operator=(T && other)` bodies with `hooks` so member accesses,
method calls, and `private:` visibility are resolved prior to inlining, and capture typechecked
in-class `fieldDefaults`. -/
def checkMoveAssignBodies (hooks : ResolveHooks) (sym : SymbolTable) (unit : CppUnit)
    (mt : MoveTable) : Except String MoveTable := do
  let mut specs := mt.specs
  let mut fieldDefs := mt.fieldDefaults
  for d in unit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        if !cd.fieldDefaults.isEmpty then
          fieldDefs := fieldDefs.insert cd.name cd.fieldDefaults
        if let some ci := sym.classes.get? cd.name then
          if let some spec0 := specs.get? cd.name then
            let checkedMc? := cd.ctors.find? fun c =>
              !c.isDeleted && isMoveCtorSig sym cd.name c.params
            let mut spec := {
              spec0 with moveCtorDecl := checkedMc?.orElse fun () => spec0.moveCtorDecl
            }
            if let some aop := spec.moveAssignDecl then
              if !aop.isDefaulted && !aop.isDeleted then
                match aop.body with
                | none =>
                  throw (s!"move assignment '{cd.name}::operator=({cd.name} &&)' " ++
                    "is declared without a definition")
                | some rawBody =>
                  let pNm := aop.param.name.getD "other"
                  let shielded := rawBody.map (shieldAssignOpStmt pNm)
                  let us := (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
                  let aopHooks := ResolveHooks.compose {
                    resolveSpecialExpr := fun _ _ e =>
                      match e with
                      | .stdCall "__cpp_self_ne" [] [] =>
                        pure (some { expr := e, ty := QualType.plain .bool })
                      | _ => pure none
                  } hooks
                  let ctx : CheckCtx := {
                    sym, curNs := ci.nsPath, curUsings := us
                    enclosingClass := some ci.canonName, thisIsConst := false
                    retTy := QualType.plain .void
                    locals := [{
                      name := pNm, ty := aop.param.ty, isLVal := true
                      isMemBacked := false, isParam := true
                    }]
                  }
                  let (checkedBody, _) ← checkStmtList aopHooks ctx shielded
                  spec := {
                    spec with moveAssignDecl := some { aop with body := some checkedBody }
                  }
            specs := specs.insert cd.name spec
  pure { mt with specs, fieldDefaults := fieldDefs }

private def prettyMovedVarName (nm : String) : String :=
  if nm == "__this__" then "this"
  else if nm.startsWith "__this__." then s!"this->{(nm.drop 9).toString}"
  else if nm.endsWith "__iv_sz" then (nm.dropEnd 7).toString
  else nm

private def validateCallTargetMoveOnly (st : MoveLowerState) (fn : String)
    (args : List CppExpr) : MoveLowerM Unit := do
  match lookupCallTargetParams st.sym st.enclosingClass? st.thisIsConst st.localTys fn args with
  | some (skipFirst, params) =>
    let checkArgs := if skipFirst then args.drop 1 else args
    MonadExcept.ofExcept (checkCallByValMoveOnly st.sym st.enclosingClass? st.thisIsConst
      st.localTys params checkArgs)
  | none =>
    if fn.startsWith fnCallSentinelPfx then
      throw "cannot resolve function-pointer call signature for move/copy safety check"

private def validateStdCallMoveOnly (st : MoveLowerState) (fn : String)
    (ts : List QualType) : MoveLowerM Unit := do
  if fn == "__cpp_min" || fn == "__cpp_max" || fn == "__cpp_clamp" then
    if let some valTy := ts.head? then
      if let some cls := classNameOfQualType? st.sym valTy then
        if isMoveSensitiveClass st.sym cls then
          throw (s!"std::{fn.drop 6} cannot copy move-only/RAII class '{cls}' by value")
  else if fn == "__cpp_find" then
    if let some targetTy := ts[1]? then
      if !targetTy.isAnyRef then
        if let some cls := classNameOfQualType? st.sym targetTy then
          if (st.sym.classes.get? cls).any (·.isNonTriviallyCopyable) then
            throw (s!"std::find cannot bitwise-copy non-trivially-copyable class '{cls}' " ++
              "by value")

/-- Clear the source discriminant / engaged tag (and zero the RAII leaf) of a moved-from
`optional<T>` / `expected<T, E>` local `srcNm` of value type `plainTy`. For `expected<T, E>`,
preserves `srcNm.error()` when `srcNm` was already unengaged (`!srcNm.has_value()`). -/
private def emitClearMovedStdSrc (plainTy : QualType) (srcNm : String) :
    MoveLowerM (List CppStmt) := do
  match plainTy.ty with
  | .optional elem =>
    pure [.assign (.var srcNm) none (.optNone (some { elem with isConst := false }))]
  | .expected _ _ =>
    let zTmp ← freshMoveTmp "clrexp"
    registerMoveLocal zTmp plainTy
    let flagE := CppExpr.stdCall "__cpp_sroa_flag" [] [.var srcNm]
    pure [
      .decl plainTy zTmp .zeroInit,
      mkMarkDead zTmp,
      .ifStmt flagE (.block [.assign (.var srcNm) none (.var zTmp)]) none
    ]
  | _ =>
    let zTmp ← freshMoveTmp "clrstd"
    registerMoveLocal zTmp plainTy
    pure [.decl plainTy zTmp .zeroInit, mkMarkDead zTmp, .assign (.var srcNm) none (.var zTmp)]

/-- Emit a regular (non-move) subobject constructor call `subCtorMangled(cargs')` targeting
`(dstExpr, dstLv, dstIsMem)` of class `subCls`. -/
private def emitSubobjCtorInit (subCls : String) (subCi : ClassInfo)
    (dstExpr : CppExpr) (dstLv : CppLVal) (dstIsMem : Bool)
    (subCtorMangled : String) (cargs' : List CppExpr) : MoveLowerM (List CppStmt) := do
  let st ← get
  let isRegCopyCtor := (subCi.kind matches .regHandle _) && subCi.hasCopyCtor &&
    (findCtorByMangled st.sym subCtorMangled).any fun (_, ciC) => isCopyCtorSig subCls ciC.params
  if isRegCopyCtor then
    pure [.assign dstLv none (.call [s!"{subCtorMangled}__val"] true cargs')]
  else if dstIsMem then
    pure [.callStmt [] [s!"{subCtorMangled}__mem"] true (.unary .addrOf dstExpr :: cargs')]
  else match subCi.kind with
    | .regHandle _ =>
      pure [.assign dstLv none (.call [s!"{subCtorMangled}__val"] true cargs')]
    | .sroa _ =>
      let subTmp ← freshMoveTmp "sub"
      let subTy := QualType.plain (.structTag [subCls] false)
      registerMoveLocal subTmp subTy
      let declS := CppStmt.decl subTy subTmp (.ctorArgs [.call [subCtorMangled] true cargs'])
      let xfer := emitMemberwiseTransfer st.sym dstLv (.var subTmp) subCls
      pure ([declS] ++ xfer ++ [mkMarkDead subTmp])
    | .memOnly =>
      throw s!"non-SROA member class '{subCls}' cannot be initialized in non-memory object"

private def exprToMoveLValSt? (st : MoveLowerState) (e : CppExpr) : Option CppLVal :=
  exprToMoveLValIn? st.sym st.enclosingClass? st.thisIsConst st.localTys e

/-- Bind a memory-backed lvalue, `span<T>` element, or ref-returning call `src'` to a `T &`
variable (reusing `.var` directly when possible) and register any fresh `sref` in `st.localTys`. -/
private def bindMemMoveSrcRef? (valTy : QualType) (src' : CppExpr) :
    MoveLowerM (Option (String × List CppStmt × Option String)) := do
  let stNow ← get
  match exprToMoveLValSt? stNow src' with
  | some srcLv =>
    if isMoveLValMemBacked stNow srcLv then
      match srcLv with
      | .var sNm =>
        let skipDead :=
          (stNow.localTys.get? sNm).any (·.isAnyRef) || stNow.addrTakenLocals.contains sNm
        let markDead? := if skipDead then none else some sNm
        pure (some (sNm, [], markDead?))
      | _ =>
        let rNm ← freshMoveTmp "sref"
        let refTy := QualType.plain (.ref { valTy.stripRef with isConst := false })
        registerMoveLocal rNm refTy
        pure (some (rNm, [.decl refTy rNm (.expr src')], none))
    else pure none
  | none =>
    let refElem? : Option QualType :=
      match exprRetRefTy? stNow src' with
      | some rty => some rty.stripRef
      | none => (spanElemQual? src').map stripRValRefKeepConst
    if let some elemTy := refElem? then
      if elemTy.isConst then
        throw s!"cannot std::move from const '{ppQualType elemTy}'"
      let rNm ← freshMoveTmp "sref"
      let refTy := QualType.plain (.ref { valTy.stripRef with isConst := false })
      registerMoveLocal rNm refTy
      pure (some (rNm, [.decl refTy rNm (.expr src')], none))
    else pure none

mutual
  /-- Recursively move-construct `(dstExpr, dstLv, dstIsMem)` of class `clsCanon` from
  `(srcExpr, srcLv)`. Handles user move constructors (honoring member-initializers &
  `fieldDefaults` in declaration order, hygienic body inlining & early returns) as well as
  defaulted/implicit memberwise moves (invoking subobject user `Sub(Sub &&)`). -/
  private partial def emitMoveConstructGen (rty : QualType) (clsCanon : String)
      (dstExpr : CppExpr) (dstLv : CppLVal) (dstIsMem : Bool)
      (srcExpr : CppExpr) (srcLv : CppLVal)
      (declareDst? : Option String := none) (markSrcDead? : Option String := none)
      (fuel : Nat := 16) : MoveLowerM (List CppStmt) := do
    if fuel == 0 then
      throw s!"move-construction recursion depth exceeded for class '{clsCanon}'"
    let st ← get
    let declHead : List CppStmt := match declareDst? with
      | some nm => [.decl rty nm .zeroInit]
      | none => []
    let deadTail : List CppStmt := match markSrcDead? with
      | some nm => [mkMarkDead nm]
      | none => []
    let some ci := st.sym.classes.get? clsCanon
      | return declHead ++ [.assign dstLv none srcExpr] ++ deadTail
    if st.mt.deletedMoveCtor.contains clsCanon || hasDeletedMoveCtor st.sym clsCanon ci ||
       ((ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveCtor) then
      throw (s!"cannot move-construct class '{clsCanon}' " ++
        "(move constructor is deleted or unavailable)")
    let srcIsMem := isMoveLValMemBacked st srcLv
    if let some nm := declareDst? then
      registerMoveLocal nm rty
    let spec? := st.mt.specs.get? clsCanon
    let clsDefaults := st.mt.fieldDefaults.getD clsCanon []
    match spec?.bind (·.moveCtorDecl) with
    | some mc =>
      if !mc.isDefaulted then
        let some rawBody := mc.body
          | throw s!"move constructor '{clsCanon}({clsCanon} &&)' is declared without a definition"
        let otherNm := (mc.params.head?.bind (·.name)).getD "other"
        let hasMeth :=
          rawBody.any (stmtHasMethodOnThisOrParam otherNm) ||
          mc.inits.any fun mi => mi.args.any (exprHasMethodOnThisOrParam otherNm)
        let needDstStage :=
          !dstIsMem && !(dstLv matches .var _) && (ci.kind matches .regHandle _) && hasMeth
        let needSrcStage :=
          !srcIsMem && !(srcLv matches .var _) && (ci.kind matches .regHandle _) && hasMeth
        if needDstStage || needSrcStage then
          let (dStagePre, dE, dLv, dStagePost) ←
            if needDstStage then
              let dt ← freshMoveTmp "rdst"
              registerMoveLocal dt rty
              pure ([CppStmt.decl rty dt .zeroInit], CppExpr.var dt, CppLVal.var dt,
                [CppStmt.assign dstLv none (.var dt), mkMarkDead dt])
            else pure ([], dstExpr, dstLv, [])
          let (sStagePre, sE, sLv, sStagePost) ←
            if needSrcStage then
              let stmp ← freshMoveTmp "rsrc"
              registerMoveLocal stmp rty
              pure ([CppStmt.decl rty stmp (.expr srcExpr)], CppExpr.var stmp, CppLVal.var stmp,
                [CppStmt.assign srcLv none (.var stmp), mkMarkDead stmp])
            else pure ([], srcExpr, srcLv, [])
          let inner ← emitMoveConstructGen rty clsCanon dE dLv dstIsMem sE sLv none none (fuel - 1)
          return declHead ++ dStagePre ++ sStagePre ++ inner ++ sStagePost ++ dStagePost ++ deadTail
        let initCfg : MoveSubstCfg := {
          dstExpr, dstLv, dstIsMem, srcExpr, srcLv, otherParam := otherNm, selfNeVal := true
        }
        let mut initStmts : List CppStmt := []
        for fi in ci.fields do
          if fi.name == "__vtag" then
            if ci.isPolymorphic && dstIsMem then
              initStmts := initStmts ++ emitDerivedVtagStmt st.sym ci dstExpr dstIsMem
            continue
          let mi? := mc.inits.find? (·.fieldName == fi.name)
          let defE? := (clsDefaults.find? (·.1 == fi.name)).map (·.2)
          let fDstE := CppExpr.field dstExpr fi.name
          let fDstLv := CppLVal.dot dstLv fi.name
          match nonUnionClassOfQualType? st.sym fi.ty with
          | some subCls =>
            let some subCi := st.sym.classes.get? subCls
              | throw s!"unknown member class '{subCls}'"
            let fStmts ← emitOneClassFieldInit initCfg fi.ty subCls subCi fDstE fDstLv dstIsMem
              mi? defE? (fuel - 1)
            initStmts := initStmts ++ fStmts
            if fi.name == "__base" then
              initStmts := initStmts ++ emitDerivedVtagStmt st.sym ci dstExpr dstIsMem
          | none =>
            let initE? := (mi?.bind (·.args.head?)).orElse fun () => defE?
            if let some ie := initE? then
              let ieSubst ← substMoveExprM initCfg {} ie
              let (preI, tempsI, ie') ← withIsolatedMovePre (lowerMoveExpr true (fuel - 1) ieSubst)
              initStmts := initStmts ++ preI ++ [.assign fDstLv none ie'] ++
                emitLiveTempCleanups tempsI
        let rawInlined ← inlineMoveBodyRaw dstExpr dstLv dstIsMem srcExpr srcLv otherNm true rawBody
        let bodyStmts ←
          if rawInlined.isEmpty then pure []
          else do
            mergeAddrTakenForInlined rawInlined
            pure (unwrapDeadOnlyMoveBlock st.sym (← lowerMoveStmtList (fuel - 1) rawInlined))
        return declHead ++ initStmts ++ bodyStmts ++ deadTail
    | none => pure ()
    -- Defaulted or implicit memberwise move construction (recursively invokes subobject moves!)
    let mut memStmts : List CppStmt := []
    for fi in ci.fields do
      if fi.name == "__vtag" then
        if ci.isPolymorphic && dstIsMem then
          memStmts := memStmts ++ emitDerivedVtagStmt st.sym ci dstExpr dstIsMem
        continue
      let fDstE := CppExpr.field dstExpr fi.name
      let fDstLv := CppLVal.dot dstLv fi.name
      let fSrcE := CppExpr.field srcExpr fi.name
      let fSrcLv := CppLVal.dot srcLv fi.name
      let step ← emitDefaultMoveField fi.ty fDstE fDstLv dstIsMem fSrcE fSrcLv false (fuel - 1)
      memStmts := memStmts ++ step
      if fi.name == "__base" then
        memStmts := memStmts ++ emitDerivedVtagStmt st.sym ci dstExpr dstIsMem
    pure (declHead ++ memStmts ++ deadTail)

  /-- Emit memberwise defaulted move-construction (`isAssign = false`) or move-assignment
  (`isAssign = true`) for a single field/element of type `qt`. -/
  private partial def emitDefaultMoveField (qt : QualType)
      (dstExpr : CppExpr) (dstLv : CppLVal) (dstIsMem : Bool)
      (srcExpr : CppExpr) (srcLv : CppLVal) (isAssign : Bool) (fuel : Nat) :
      MoveLowerM (List CppStmt) := do
    if fuel == 0 then return []
    let st ← get
    match nonUnionClassOfQualType? st.sym qt with
    | some subCls =>
      if isAssign then
        emitMoveAssignGen subCls dstExpr dstLv dstIsMem srcExpr srcLv none none (fuel - 1)
      else
        emitMoveConstructGen qt subCls dstExpr dstLv dstIsMem srcExpr srcLv none none (fuel - 1)
    | none =>
      match qt.ty with
      | .array elem (some n) =>
        let mut out : List CppStmt := []
        for i in [:n] do
          let idxE := CppExpr.intLit (Int.ofNat i) .ull true
          let dE := CppExpr.index dstExpr idxE
          let dLv := CppLVal.index dstExpr idxE
          let sE := CppExpr.index srcExpr idxE
          let sLv := CppLVal.index srcExpr idxE
          let sub ← emitDefaultMoveField elem dE dLv dstIsMem sE sLv isAssign (fuel - 1)
          out := out ++ sub
        pure out
      | .array _ none => pure []
      | _ =>
        let zeroS :=
          if qt.isConst then [] else [.assign srcLv none (zeroExprForQualType st.sym qt)]
        pure (.assign dstLv none srcExpr :: zeroS)

  /-- Emit initialization of a single class-typed member field `(fDstE, fDstLv)` inside a
  user-written move constructor or constructor with move-inits. -/
  private partial def emitOneClassFieldInit (substCfg? : Option MoveSubstCfg)
      (fTy : QualType) (subCls : String) (subCi : ClassInfo)
      (fDstE : CppExpr) (fDstLv : CppLVal) (dstIsMem : Bool)
      (mi? : Option MemberInit) (defE? : Option CppExpr) (fuel : Nat) :
      MoveLowerM (List CppStmt) := do
    let st ← get
    let substE (e : CppExpr) : MoveLowerM CppExpr :=
      match substCfg? with
      | some cfg => substMoveExprM cfg {} e
      | none => pure e
    let ctorCall? : Option (String × List CppExpr) := match mi? with
      | some mi =>
        match mi.args with
        | [.call [cm] _ cargs] => some (cm, cargs)
        | _ => none
      | none =>
        match subCi.ctors.find? (fun c => !c.isDeleted && c.params.all (·.defaultVal.isSome)) with
        | some defC => some (defC.mangledName, [])
        | none =>
          if subCi.ctors.isEmpty && (subCi.needsDtor || subCi.isPolymorphic) then
            some (s!"{subCls}__ctor", [])
          else none
    match ctorCall? with
    | some (cm, rawArgs) =>
      let isSubMove := (findCtorByMangled st.sym cm).any fun (cCls, ciC) =>
        cCls == subCls && isMoveCtorSig st.sym subCls ciC.params
      if isSubMove then
        match rawArgs with
        | [argRaw] =>
          let argSubst ← substE argRaw
          let (preA, tempsA, resStmts) ← withIsolatedMovePre do
            match argSubst with
            | .stdMove sub0 =>
              match peelStdMove sub0 with
              | .var srcNm =>
                let stNow ← get
                let srcIsRef := (stNow.localTys.get? srcNm).any (·.isRef)
                let markDead? :=
                  if substCfg?.isSome || srcIsRef || stNow.addrTakenLocals.contains srcNm then none
                  else some srcNm
                emitMoveConstructGen fTy subCls fDstE fDstLv dstIsMem (.var srcNm) (.var srcNm)
                  none markDead? fuel
              | sub =>
                let sub' ← lowerMoveExpr false fuel sub
                let stNow ← get
                if let some vTy := inferMoveExprTy stNow sub' then
                  if vTy.isConst then
                    throw s!"cannot std::move from const '{ppQualType vTy}'"
                if let some (sref, bindSrc, _) ← bindMemMoveSrcRef? fTy sub' then
                  let mv ← emitMoveConstructGen fTy subCls fDstE fDstLv dstIsMem
                    (.var sref) (.var sref) none none fuel
                  pure (bindSrc ++ mv)
                else match exprToMoveLValSt? stNow sub' with
                  | some subLv =>
                    emitMoveConstructGen fTy subCls fDstE fDstLv dstIsMem sub' subLv none none fuel
                  | none =>
                    if let some (bindB, bE, bLv) ← materializePrvalFieldSrc? sub' then
                      let mv ← emitMoveConstructGen fTy subCls fDstE fDstLv dstIsMem
                        bE bLv none none fuel
                      pure (bindB ++ mv)
                    else
                      let tmp ← freshMoveTmp "init"
                      registerMoveLocal tmp fTy
                      let bindT := CppStmt.decl fTy tmp (.expr sub')
                      let mv ← emitMoveConstructGen fTy subCls fDstE fDstLv dstIsMem
                        (.var tmp) (.var tmp) none (some tmp) fuel
                      pure (bindT :: mv)
            | prval =>
              let p' ← lowerMoveExpr true fuel prval
              let tmp ← freshMoveTmp "init"
              registerMoveLocal tmp fTy
              let bindT := CppStmt.decl fTy tmp (.expr p')
              let xfer := emitMemberwiseTransfer (← get).sym fDstLv (.var tmp) subCls
              pure ([bindT] ++ xfer ++ [mkMarkDead tmp])
          pure (preA ++ resStmts ++ emitLiveTempCleanups tempsA)
        | _ => throw s!"malformed move constructor initializer for '{subCls}'"
      else
        let flags :=
          callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys cm rawArgs
        let (preA, tempsA, cargs') ← withIsolatedMovePre do
          let mut out : List CppExpr := []
          for (a, cFlag) in rawArgs.zip flags do
            let aS ← substE a
            out := out ++ [← lowerMoveExpr cFlag fuel aS]
          pure out
        let callS ← emitSubobjCtorInit subCls subCi fDstE fDstLv dstIsMem cm cargs'
        pure (preA ++ callS ++ emitLiveTempCleanups tempsA)
    | none =>
      let copyArg? := (mi?.bind fun m => match m.args with | [a] => some a | _ => none)
        |>.orElse fun () => defE?
      match copyArg? with
      | some rawCopy =>
        let copySubst ← substE rawCopy
        let (preC, tempsC, copy') ← withIsolatedMovePre (lowerMoveExpr true fuel copySubst)
        let stNow ← get
        let copyStmts :=
          if subCi.kind matches .regHandle _ then [CppStmt.assign fDstLv none copy']
          else emitMemberwiseTransfer stNow.sym fDstLv copy' subCls
        pure (preC ++ copyStmts ++ emitLiveTempCleanups tempsC)
      | none => pure []

  /-- Recursively move-assign `(dstExpr, dstLv, dstIsMem)` of class `clsCanon` from
  `(srcExpr, srcLv)`. Handles user `operator=(T &&)` (hygienically inlined with early-return
  labels) and defaulted/implicit memberwise move-assignment (ISO C++ `[class.copy.assign]/12`:
  memberwise `Sub::operator=(Sub &&)` without calling `~Parent()` on `dst`). -/
  private partial def emitMoveAssignGen (clsCanon : String)
      (dstExpr : CppExpr) (dstLv : CppLVal) (dstIsMem : Bool)
      (srcExpr : CppExpr) (srcLv : CppLVal)
      (markSrcDead? : Option String := none)
      (markDstLive? : Option String := none)
      (fuel : Nat := 16) : MoveLowerM (List CppStmt) := do
    if fuel == 0 then
      throw s!"move-assignment recursion depth exceeded for class '{clsCanon}'"
    let st ← get
    let tailMarkers : List CppStmt :=
      (match markSrcDead? with | some s => [mkMarkDead s] | none => []) ++
      (match markDstLive? with | some d => [mkMarkLive d] | none => [])
    let some ci := st.sym.classes.get? clsCanon
      | return [.assign dstLv none srcExpr] ++ tailMarkers
    if st.mt.deletedMoveAssign.contains clsCanon ||
       ((ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveAssign) then
      throw s!"cannot move-assign class '{clsCanon}' (move assignment is deleted or unavailable)"
    let spec? := st.mt.specs.get? clsCanon
    match spec?.bind (·.moveAssignDecl) with
    | some ma =>
      if !ma.isDefaulted then
        let some rawBody := ma.body
          | throw (s!"move assignment '{clsCanon}::operator=({clsCanon} &&)' " ++
              "is declared without a definition")
        let otherNm := ma.param.name.getD "other"
        let clsTy := QualType.plain (.structTag [clsCanon] false)
        let hasMeth := rawBody.any (stmtHasMethodOnThisOrParam otherNm)
        let needDstStage :=
          !dstIsMem && !(dstLv matches .var _) && (ci.kind matches .regHandle _) && hasMeth
        let srcIsMem := isMoveLValMemBacked st srcLv
        let needSrcStage :=
          !srcIsMem && !(srcLv matches .var _) && (ci.kind matches .regHandle _) && hasMeth
        if needDstStage || needSrcStage then
          let (dPre, dE, dLv, dPost) ←
            if needDstStage then
              let dt ← freshMoveTmp "rdst"
              registerMoveLocal dt clsTy
              pure ([CppStmt.decl clsTy dt (.expr dstExpr)], CppExpr.var dt, CppLVal.var dt,
                [CppStmt.assign dstLv none (.var dt), mkMarkDead dt])
            else pure ([], dstExpr, dstLv, [])
          let (sPre, sE, sLv, sPost) ←
            if needSrcStage then
              let stmp ← freshMoveTmp "rsrc"
              registerMoveLocal stmp clsTy
              pure ([CppStmt.decl clsTy stmp (.expr srcExpr)], CppExpr.var stmp, CppLVal.var stmp,
                [CppStmt.assign srcLv none (.var stmp), mkMarkDead stmp])
            else pure ([], srcExpr, srcLv, [])
          let inner ← emitMoveAssignGen clsCanon dE dLv dstIsMem sE sLv none none (fuel - 1)
          return dPre ++ sPre ++ inner ++ sPost ++ dPost ++ tailMarkers
        let rawInlined ← inlineMoveBodyRaw dstExpr dstLv dstIsMem srcExpr srcLv otherNm true rawBody
        let bodyStmts ←
          if rawInlined.isEmpty then pure []
          else do
            mergeAddrTakenForInlined rawInlined
            pure (unwrapDeadOnlyMoveBlock st.sym (← lowerMoveStmtList (fuel - 1) rawInlined))
        return bodyStmts ++ tailMarkers
    | none => pure ()
    -- Defaulted / implicit memberwise move assignment (ISO C++ `[class.copy.assign]/12`:
    -- memberwise move-assign each field/base; never call `~Parent()` which double-destroys subobjs)
    let mut memStmts : List CppStmt := []
    for fi in ci.fields do
      if fi.name == "__vtag" then continue
      let fDstE := CppExpr.field dstExpr fi.name
      let fDstLv := CppLVal.dot dstLv fi.name
      let fSrcE := CppExpr.field srcExpr fi.name
      let fSrcLv := CppLVal.dot srcLv fi.name
      let step ← emitDefaultMoveField fi.ty fDstE fDstLv dstIsMem fSrcE fSrcLv true (fuel - 1)
      memStmts := memStmts ++ step
    pure (memStmts ++ tailMarkers)

  /-- Move-assign from temporary `tmp` into arbitrary `dstLv` (binding a single `T &` when
  `dstLv` is memory-backed so address/index side effects execute once). -/
  private partial def emitMoveAssignToLVal (dstTy : QualType) (clsCanon : String)
      (dstLv : CppLVal) (tmp : String) (fuel : Nat) : MoveLowerM (List CppStmt) := do
    let st ← get
    if isMoveLValMemBacked st dstLv then
      let (dstRef, bindDst) ← match dstLv with
        | .var refNm => pure (refNm, [])
        | _ =>
          let rNm ← freshMoveTmp "dref"
          let refTy := QualType.plain (.ref { dstTy.stripRef with isConst := false })
          registerMoveLocal rNm refTy
          pure (rNm, [CppStmt.decl refTy rNm (.expr (moveLValToExpr dstLv))])
      let stmts ← emitMoveAssignGen clsCanon (.var dstRef) (.var dstRef) true
        (.var tmp) (.var tmp) (some tmp) none fuel
      pure (bindDst ++ stmts)
    else
      let dstE := moveLValToExpr dstLv
      emitMoveAssignGen clsCanon dstE dstLv false (.var tmp) (.var tmp) (some tmp) none fuel

  /-- Materialize move-construction of a fresh transfer temporary `tmp` from an ALREADY-LOWERED
  `.stdMove` operand `sub'`, marking `tmp` dead ONLY when `markTmpDead = true`. -/
  private partial def emitMoveToFreshTemp (clsCanon : String) (valTy : QualType)
      (sub' : CppExpr) (markTmpDead : Bool) (fuel : Nat) : MoveLowerM String := do
    let st ← get
    let plainTy := { stripRValRefType valTy.stripRef with isConst := false }
    let ci? := st.sym.classes.get? clsCanon
    let dstIsMem := ci?.any fun ci => ci.kind == .memOnly
    let tmp ← freshMoveTmp "xfer"
    match sub' with
    | .var srcNm =>
      if let some lty := st.localTys.get? srcNm then
        if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
          throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
      let srcIsRef := (st.localTys.get? srcNm).any (·.isRef)
      let skipDead := srcIsRef || st.addrTakenLocals.contains srcNm
      let stmts ← emitMoveConstructGen plainTy clsCanon (.var tmp) (.var tmp) dstIsMem
        (.var srcNm) (.var srcNm) (some tmp) (if skipDead then none else some srcNm) fuel
      for s in stmts do emitMovePre s
    | _ =>
      if let some vTy := inferMoveExprTy st sub' then
        if vTy.isConst then
          throw s!"cannot std::move from const '{ppQualType vTy}'"
      if let some (sref, bindSrc, _) ← bindMemMoveSrcRef? plainTy sub' then
        for s in bindSrc do emitMovePre s
        let stmts ← emitMoveConstructGen plainTy clsCanon (.var tmp) (.var tmp) dstIsMem
          (.var sref) (.var sref) (some tmp) none fuel
        for s in stmts do emitMovePre s
      else match exprToMoveLValSt? st sub' with
        | some srcLv =>
          let stmts ← emitMoveConstructGen plainTy clsCanon (.var tmp) (.var tmp) dstIsMem
            sub' srcLv (some tmp) none fuel
          for s in stmts do emitMovePre s
        | none =>
          if let some (bindB, bE, bLv) ← materializePrvalFieldSrc? sub' then
            for s in bindB do emitMovePre s
            let stmts ← emitMoveConstructGen plainTy clsCanon (.var tmp) (.var tmp) dstIsMem
              bE bLv (some tmp) none fuel
            for s in stmts do emitMovePre s
          else
            registerMoveLocal tmp plainTy
            emitMovePre (.decl plainTy tmp (.expr sub'))
    if markTmpDead then
      emitMovePre (mkMarkDead tmp)
    else if let some dm := ci?.bind (·.dtorMangledName) then
      recordLiveXferTemp tmp dm
    pure tmp

  /-- Complete lowering of `.stdMove` on an ALREADY-LOWERED operand `sub'` (guarantees `sub` is
  lowered at most once). -/
  private partial def finishLoweredStdMove (consume : Bool) (fuel : Nat) (sub' : CppExpr) :
      MoveLowerM CppExpr := do
    if !consume then return sub'
    let stNow ← get
    match sub' with
    | .var srcNm =>
      if let some lty := stNow.localTys.get? srcNm then
        if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
          throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
        let valTy := stripRValRefType lty.stripRef
        if let some clsCanon := classNameOfQualType? stNow.sym valTy then
          let tmp ← emitMoveToFreshTemp clsCanon valTy (.var srcNm) true fuel
          return .var tmp
        if stdTyNeedsRaiiDtor stNow.sym valTy then
          let plainTy := { valTy with isConst := false }
          let tmp ← freshMoveTmp "xfer"
          registerMoveLocal tmp plainTy
          let keepLive := stNow.addrTakenLocals.contains srcNm
          if !lty.isRef then emitMovePre (mkMarkDead srcNm)
          emitMovePre (.decl plainTy tmp (.expr (.var srcNm)))
          for s in (← emitClearMovedStdSrc plainTy srcNm) do emitMovePre s
          if !lty.isRef && keepLive then emitMovePre (mkMarkLive srcNm)
          emitMovePre (mkMarkDead tmp)
          return .var tmp
      pure (.var srcNm)
    | _ =>
      let isLv :=
        isSyntacticLValIn stNow.sym stNow.enclosingClass? stNow.thisIsConst stNow.localTys sub'
      if isLv then
        if let some valTy := inferMoveExprTy stNow sub' then
          if valTy.isConst then
            throw s!"cannot std::move from const '{ppQualType valTy}'"
          if let some clsCanon := classNameOfQualType? stNow.sym valTy then
            if let some ci := stNow.sym.classes.get? clsCanon then
              if ci.hasMoveCtor || ci.isMoveOnly || ci.needsDtor ||
                 hasDeletedMoveCtor stNow.sym clsCanon ci then
                let tmp ← emitMoveToFreshTemp clsCanon valTy sub' true fuel
                return .var tmp
      pure sub'

  /-- Lower `optional<T>::value_or` / `expected<T, E>::value_or` for move-only `.regHandle` RAII
  (or nested move-only `optional`) payloads: branch on `flag`, transfer the chosen owner into
  `resTmp`, dead-mark the receiver (and `defTmp` iff chosen), and destroy any unchosen fallback. -/
  private partial def lowerMoveValueOr (consume : Bool) (fuel : Nat) (fn : String)
      (ts : List QualType) (recvE defE : CppExpr) : MoveLowerM CppExpr := do
    let st ← get
    let ts' := ts.map stripRValRefType
    let some valTy := ts'.head?
      | return .stdCall fn ts' [← lowerMoveExpr (recvE matches .stdMove _) fuel recvE,
          ← lowerMoveExpr true fuel defE]
    let plainVal := { valTy.stripRef with isConst := false }
    let isMoveOnlyVal := stdTyIsMoveOnlyRaii st.sym plainVal ||
      (classNameOfQualType? st.sym plainVal).any fun c =>
        (st.sym.classes.get? c).any fun ci => ci.needsDtor && !ci.hasCopyCtor
    if !isMoveOnlyVal then
      let recv' ← lowerMoveExpr (recvE matches .stdMove _) fuel recvE
      let def' ← lowerMoveExpr true fuel defE
      return .stdCall fn ts' [recv', def']
    let recvTy : QualType :=
      if fn == "__cpp_opt_valor" then QualType.plain (.optional plainVal)
      else QualType.plain (.expected plainVal (ts'[1]?.getD (QualType.plain CppType.u32)))
    let recv0 ← lowerMoveExpr true fuel recvE
    let recvVar ← match recv0 with
      | .var nm => pure nm
      | _ =>
        let rTmp ← freshMoveTmp "vorecv"
        registerMoveLocal rTmp recvTy
        emitMovePre (.decl recvTy rTmp (.expr recv0))
        emitMovePre (mkMarkDead rTmp)
        pure rTmp
    let def0 ← lowerMoveExpr true fuel defE
    let defTmp ← freshMoveTmp "vodef"
    registerMoveLocal defTmp plainVal
    emitMovePre (.decl plainVal defTmp (.expr def0))
    let resTmp ← freshMoveTmp "vo"
    registerMoveLocal resTmp plainVal
    emitMovePre (.decl plainVal resTmp .zeroInit)
    let unchkRaw :=
      if fn == "__cpp_opt_valor" then
        CppExpr.stdCall "__cpp_opt_unchk" [plainVal] [.var recvVar]
      else
        CppExpr.stdCall "__cpp_exp_unchk" ts' [.var recvVar]
    let flagE := CppExpr.stdCall "__cpp_sroa_flag" [] [.var recvVar]
    emitMovePre (.ifStmt flagE
      (.block [.assign (.var resTmp) none unchkRaw])
      (some (.block [.assign (.var resTmp) none (.var defTmp), mkMarkDead defTmp])))
    if consume then
      emitMovePre (mkMarkDead resTmp)
    else if let some clsCanon := classNameOfQualType? st.sym plainVal then
      if let some dm := (st.sym.classes.get? clsCanon).bind (·.dtorMangledName) then
        recordLiveXferTemp resTmp dm
    pure (.var resTmp)

  private partial def lowerMoveExpr (consume : Bool) (fuel : Nat) (e : CppExpr) :
      MoveLowerM CppExpr := do
    let st ← get
    match e with
    | .stdMove sub0 =>
      let inner := peelStdMove sub0
      if !consume then
        return ← lowerMoveExpr false fuel inner
      match inner with
      | .var srcNm => finishLoweredStdMove true fuel (.var srcNm)
      | _ =>
        let sub' ← lowerMoveExpr false fuel inner
        finishLoweredStdMove true fuel sub'
    | .stdCall "__cpp_ivec_moved" [] [.var szNm] =>
      emitMovePre (.assign (.var szNm) none (.intLit 0 .ull true))
      pure (.intLit 0 .none true)
    -- Direct temporary move-ctor call `C__ctor__rr_s_C__val(arg)` / `__sroa(arg)`
    | .call [fn] isG [arg] =>
      if let some clsCanon := isMoveCtorHelper? st.sym fn then
        let valTy := QualType.plain (.structTag [clsCanon] false)
        match arg with
        | .stdMove inner0 =>
          let inner := peelStdMove inner0
          let sub' ← match inner with
            | .var _ => pure inner
            | _ => lowerMoveExpr false fuel inner
          let tmp ← emitMoveToFreshTemp clsCanon valTy sub' consume fuel
          return .var tmp
        | prval =>
          let arg' ← lowerMoveExpr true fuel prval
          if consume then
            return arg'
          else
            let tmp ← freshMoveTmp "xfer"
            registerMoveLocal tmp valTy
            emitMovePre (.decl valTy tmp (.expr arg'))
            if let some dm := (st.sym.classes.get? clsCanon).bind (·.dtorMangledName) then
              recordLiveXferTemp tmp dm
            return .var tmp
      validateCallTargetMoveOnly st fn [arg]
      let fn' :=
        rewriteFnPtrSentinelAfterStrip st.sym st.enclosingClass? st.thisIsConst st.localTys
          fn [arg]
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn [arg]
      let arg' ← lowerMoveExpr (flags.headD false) fuel arg
      pure (.call [fn'] isG [arg'])
    | .call [fn] isG args =>
      validateCallTargetMoveOnly st fn args
      let fn' :=
        rewriteFnPtrSentinelAfterStrip st.sym st.enclosingClass? st.thisIsConst st.localTys
          fn args
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn args
      let mut args' : List CppExpr := []
      for (a, cFlag) in args.zip flags do
        args' := args' ++ [← lowerMoveExpr cFlag fuel a]
      pure (.call [fn'] isG args')
    | .call fn isG as =>
      pure (.call fn isG (← as.mapM (lowerMoveExpr false fuel)))
    | .callExpr callee as =>
      let callee' ← lowerMoveExpr false fuel callee
      pure (.callExpr callee' (← as.mapM (lowerMoveExpr true fuel)))
    | .cast t s =>
      MonadExcept.ofExcept
        (checkCastMoveSafety st.sym st.enclosingClass? st.thisIsConst st.localTys t s)
      pure (.cast (stripRValRefType t) (← lowerMoveExpr false fuel s))
    | .staticCast t s =>
      MonadExcept.ofExcept
        (checkCastMoveSafety st.sym st.enclosingClass? st.thisIsConst st.localTys t s)
      pure (.staticCast (stripRValRefType t) (← lowerMoveExpr false fuel s))
    | .reinterpretCast t s =>
      MonadExcept.ofExcept
        (checkCastMoveSafety st.sym st.enclosingClass? st.thisIsConst st.localTys t s)
      pure (.reinterpretCast (stripRValRefType t) (← lowerMoveExpr false fuel s))
    | .sizeofTy t => pure (.sizeofTy (stripRValRefType t))
    | .sizeofExpr s => pure (.sizeofExpr s)
    | .offsetof t fld => pure (.offsetof (stripRValRefType t) fld)
    | .unary op s => pure (.unary op (← lowerMoveExpr false fuel s))
    | .binary .logand l r =>
      let l' ← lowerMoveExpr false fuel l
      let (rPre, rTemps, r') ← withIsolatedMovePre (lowerMoveExpr false fuel r)
      if rPre.isEmpty && rTemps.isEmpty then pure (.binary .logand l' r')
      else
        let sc ← freshMoveTmp "sc"
        emitMovePre (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitMovePre (.ifStmt l'
          (.block (rPre ++ [.assign (.var sc) none r'] ++ emitLiveTempCleanups rTemps)) none)
        pure (.var sc)
    | .binary .logor l r =>
      let l' ← lowerMoveExpr false fuel l
      let (rPre, rTemps, r') ← withIsolatedMovePre (lowerMoveExpr false fuel r)
      if rPre.isEmpty && rTemps.isEmpty then pure (.binary .logor l' r')
      else
        let sc ← freshMoveTmp "sc"
        emitMovePre (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitMovePre (.ifStmt (.unary .lognot l')
          (.block (rPre ++ [.assign (.var sc) none r'] ++ emitLiveTempCleanups rTemps)) none)
        pure (.var sc)
    | .binary op l r =>
      pure (.binary op (← lowerMoveExpr false fuel l) (← lowerMoveExpr false fuel r))
    | .ternary c t f =>
      MonadExcept.ofExcept
        (checkTernaryMoveSafety st.sym st.enclosingClass? st.thisIsConst st.localTys t f)
      let c' ← lowerMoveExpr false fuel c
      let (tPre, tTemps, t') ← withIsolatedMovePre (lowerMoveExpr consume fuel t)
      let (fPre, fTemps, f') ← withIsolatedMovePre (lowerMoveExpr consume fuel f)
      if tPre.isEmpty && fPre.isEmpty && tTemps.isEmpty && fTemps.isEmpty then
        pure (.ternary c' t' f')
      else
        throw "std::move of class object inside '?:' branch must be bound in an if/else"
    | .field b fld =>
      let b' ← lowerMoveExpr false fuel b
      let fExpr := CppExpr.field b' fld
      if consume then
        let stNow ← get
        if (exprToMoveLValSt? stNow fExpr).isNone then
          if let some valTy := inferMoveExprTy stNow fExpr then
            if let some clsCanon := classNameOfQualType? stNow.sym valTy then
              if let some ci := stNow.sym.classes.get? clsCanon then
                if ci.hasMoveCtor || ci.isMoveOnly || ci.needsDtor ||
                   hasDeletedMoveCtor stNow.sym clsCanon ci then
                  let tmp ← emitMoveToFreshTemp clsCanon valTy fExpr true fuel
                  return .var tmp
      pure fExpr
    | .arrow p fld => pure (.arrow (← lowerMoveExpr false fuel p) fld)
    | .index a i => pure (.index (← lowerMoveExpr false fuel a) (← lowerMoveExpr false fuel i))
    | .methodCall o m as =>
      let o0 ← lowerMoveExpr false fuel o
      let o' ←
        match spanElemQual? o0 with
        | some elem =>
          if (classNameOfQualType? st.sym elem).any fun c =>
              (st.sym.classes.get? c).any (fun ci => ci.kind matches .sroa _) then
            let mref ← freshMoveTmp "mref"
            let refTy := QualType.plain (.ref elem)
            registerMoveLocal mref refTy
            emitMovePre (.decl refTy mref (.expr o0))
            pure (.var mref)
          else pure o0
        | none => pure o0
      let flags := methodArgConsumeFlags st.sym m as.length
      let mut as' : List CppExpr := []
      for (a, cFlag) in as.zip flags do
        as' := as' ++ [← lowerMoveExpr cFlag fuel a]
      pure (.methodCall o' m as')
    | .arrowMethodCall p m as =>
      let p' ← lowerMoveExpr false fuel p
      let flags := methodArgConsumeFlags st.sym m as.length
      let mut as' : List CppExpr := []
      for (a, cFlag) in as.zip flags do
        as' := as' ++ [← lowerMoveExpr cFlag fuel a]
      pure (.arrowMethodCall p' m as')
    | .ctorCall ty as =>
      pure (.ctorCall (stripRValRefType ty) (← as.mapM (lowerMoveExpr true fuel)))
    | .stdCall fn ts as =>
      if fn == "__cpp_exp_take" || fn == "__cpp_exp_take_chk" ||
         fn == "__cpp_opt_take" || fn == "__cpp_opt_take_chk" then
        if let [recvE] := as then
          match recvE with
          | .var srcNm =>
            let stNow ← get
            if let some lty := stNow.localTys.get? srcNm then
              let valTy := stripRValRefType lty.stripRef
              if stdTyNeedsRaiiDtor stNow.sym valTy then
                if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
                  throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
                let plainTy := { valTy with isConst := false }
                let tmp ← freshMoveTmp "xfer"
                registerMoveLocal tmp plainTy
                let keepLive := stNow.addrTakenLocals.contains srcNm
                if !lty.isRef then emitMovePre (mkMarkDead srcNm)
                emitMovePre (.decl plainTy tmp (.expr (.var srcNm)))
                for s in (← emitClearMovedStdSrc plainTy srcNm) do emitMovePre s
                if !lty.isRef && keepLive then emitMovePre (mkMarkLive srcNm)
                emitMovePre (mkMarkDead tmp)
                return .stdCall fn (ts.map stripRValRefType) [.var tmp]
            return .stdCall fn (ts.map stripRValRefType) [.var srcNm]
          | _ =>
            let recv' ← lowerMoveExpr true fuel recvE
            return .stdCall fn (ts.map stripRValRefType) [recv']
      if fn == "__cpp_opt_valor" || fn == "__cpp_exp_valor" then
        if let [recvE, defE] := as then
          return ← lowerMoveValueOr consume fuel fn ts recvE defE
      validateStdCallMoveOnly st fn ts
      pure (.stdCall fn (ts.map stripRValRefType) (← as.mapM (lowerMoveExpr false fuel)))
    | .optSome t? v => pure (.optSome (t?.map stripRValRefType) (← lowerMoveExpr true fuel v))
    | .optNone t? => pure (.optNone (t?.map stripRValRefType))
    | .expOk o? e? v? =>
      pure (.expOk (o?.map stripRValRefType) (e?.map stripRValRefType)
        (← v?.mapM (lowerMoveExpr true fuel)))
    | .expErr o? e? v =>
      pure (.expErr (o?.map stripRValRefType) (e?.map stripRValRefType)
        (← lowerMoveExpr true fuel v))
    | .spanMake t? p n =>
      pure (.spanMake (t?.map stripRValRefType) (← lowerMoveExpr false fuel p)
        (← lowerMoveExpr false fuel n))
    | .tupleLit es => pure (.tupleLit (← es.mapM (lowerMoveExpr true fuel)))
    | other => pure other

  private partial def lowerMoveLVal (fuel : Nat) (lv : CppLVal) : MoveLowerM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← lowerMoveExpr false fuel p))
    | .arrow p f => pure (.arrow (← lowerMoveExpr false fuel p) f)
    | .index a i => pure (.index (← lowerMoveExpr false fuel a) (← lowerMoveExpr false fuel i))
    | .dot b f => pure (.dot (← lowerMoveLVal fuel b) f)
    | .exprDot b f => pure (.exprDot (← lowerMoveExpr false fuel b) f)

  private partial def lowerMoveStmtList (fuel : Nat) (stmts : List CppStmt) :
      MoveLowerM (List CppStmt) := do
    let savedLocs := (← get).localTys
    let mut out : List CppStmt := []
    for s in stmts do
      let (pre, temps, ss) ← withIsolatedMovePre (lowerMoveStmt fuel s)
      let post := emitLiveTempCleanups (filterNonExtendedTemps s ss temps)
      out := out ++ pre ++ ss ++ post
    modify fun st => { st with localTys := savedLocs }
    pure out

  private partial def lowerMoveSingleBlock (fuel : Nat) (s : CppStmt) : MoveLowerM CppStmt := do
    match s with
    | .block ss => pure (.block (← lowerMoveStmtList fuel ss))
    | _ =>
      let ss ← lowerMoveStmtList fuel [s]
      match ss with
      | [one] => pure one
      | many => pure (.block many)

  /-- Lower move-assignment to a named local/ref variable `dstNm` of class `clsCanon` (`ci`). -/
  private partial def lowerMoveAssignVar (fuel : Nat) (dstNm : String) (lty : QualType)
      (clsCanon : String) (ci : ClassInfo) (rhs : CppExpr) : MoveLowerM (List CppStmt) := do
    let st ← get
    let valTy := { lty.stripRef with isConst := false }
    let dstIsMem := lty.isAnyRef || ci.kind == .memOnly || st.addrTakenLocals.contains dstNm
    let markDstLive? := if lty.isAnyRef then none else some dstNm
    if let .stdMove inner0 := rhs then
      let inner := peelStdMove inner0
      match inner with
      | .var srcNm =>
        if dstNm == srcNm then return []
        if let some slty := st.localTys.get? srcNm then
          if slty.isConst || (slty.isAnyRef && slty.stripRef.isConst) then
            throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
        let srcIsRef := (st.localTys.get? srcNm).any (·.isAnyRef)
        let markSrcDead? :=
          if srcIsRef || st.addrTakenLocals.contains srcNm then none else some srcNm
        let srcIsMem := isMoveLValMemBacked st (.var srcNm)
        if dstIsMem && srcIsMem && (lty.isAnyRef || srcIsRef) then
          let body ← emitMoveAssignGen clsCanon (.var dstNm) (.var dstNm) true
            (.var srcNm) (.var srcNm) markSrcDead? markDstLive? fuel
          return [.ifStmt
            (.binary .ne (.unary .addrOf (.var dstNm)) (.unary .addrOf (.var srcNm)))
            (.block body) none]
        return ← emitMoveAssignGen clsCanon (.var dstNm) (.var dstNm) dstIsMem
          (.var srcNm) (.var srcNm) markSrcDead? markDstLive? fuel
      | _ =>
        let src' ← lowerMoveExpr false fuel inner
        let stNow ← get
        if let some sTy := inferMoveExprTy stNow src' then
          if sTy.isConst then
            throw s!"cannot std::move from const '{ppQualType sTy}'"
        if dstIsMem then
          if let some (sref, bindSrc, markSrcDead?) ← bindMemMoveSrcRef? valTy src' then
            let body ← emitMoveAssignGen clsCanon (.var dstNm) (.var dstNm) true
              (.var sref) (.var sref) markSrcDead? markDstLive? fuel
            let guard := CppStmt.ifStmt
              (.binary .ne (.unary .addrOf (.var dstNm)) (.unary .addrOf (.var sref)))
              (.block body) none
            return bindSrc ++ [guard]
        let rhs' ← finishLoweredStdMove true fuel src'
        let tmp ← freshMoveTmp "arhs"
        registerMoveLocal tmp valTy
        let assignStmts ← emitMoveAssignGen clsCanon (.var dstNm) (.var dstNm) dstIsMem
          (.var tmp) (.var tmp) (some tmp) markDstLive? fuel
        return [.decl valTy tmp (.expr rhs')] ++ assignStmts
    let rhs' ← lowerMoveExpr true fuel rhs
    let tmp ← freshMoveTmp "arhs"
    registerMoveLocal tmp valTy
    let assignStmts ← emitMoveAssignGen clsCanon (.var dstNm) (.var dstNm) dstIsMem
      (.var tmp) (.var tmp) (some tmp) markDstLive? fuel
    pure ([.decl valTy tmp (.expr rhs')] ++ assignStmts)

  /-- Lower move-assignment to a non-var lvalue `lv` (handling pure field self-move and
  zero-temp alias-safe memory-to-memory move). -/
  private partial def lowerMoveAssignLVal (fuel : Nat) (lv : CppLVal) (rhs : CppExpr) :
      MoveLowerM (List CppStmt) := do
    let lv' ← lowerMoveLVal fuel lv
    let stPre ← get
    if let some lvTy := inferMoveLValTy stPre lv' then
      let valTy := { lvTy.stripRef with isConst := false }
      if let some clsCanon := classNameOfQualType? stPre.sym valTy then
        if let some ci := stPre.sym.classes.get? clsCanon then
          let isCopyLVal :=
            !ci.isMoveOnly && !ci.hasDeletedCopyAssign && (!ci.needsDtor || ci.hasCopyAssign) &&
            isSyntacticLValIn stPre.sym stPre.enclosingClass? stPre.thisIsConst stPre.localTys rhs
          let deferToCopy := isCopyAssignableRaiiRegHandle ci && !ci.hasMoveAssign
          if !isCopyLVal && !deferToCopy &&
             (ci.hasMoveAssign || ci.isMoveOnly || ci.needsDtor ||
              stPre.mt.deletedMoveAssign.contains clsCanon) then
            -- Pure identical field self-move (`this->m_h = std::move(this->m_h)` / `x.f = ...`)
            if let .stdMove inner0 := rhs then
              let innerP := peelStdMove inner0
              if (lv' matches .arrow .thisExpr _ | .dot (.var _) _ | .var _) &&
                 moveLValToExpr lv' == innerP then
                return []
            -- Direct zero-temp alias-safe path for `*dst = std::move(*src)` (zero stackalloc!)
            if isMoveLValMemBacked stPre lv' then
              if let .stdMove inner0 := rhs then
                let inner := peelStdMove inner0
                let src' ← match inner with
                  | .var _ => pure inner
                  | _ => lowerMoveExpr false fuel inner
                let stNow ← get
                if let some sTy := inferMoveExprTy stNow src' then
                  if sTy.isConst then
                    throw s!"cannot std::move from const '{ppQualType sTy}'"
                if let some (sref, bindSrc, markSrcDead?) ← bindMemMoveSrcRef? valTy src' then
                  let refTy := QualType.plain (.ref valTy)
                  let (dref, bindDst) ← match lv' with
                    | .var dNm => pure (dNm, [])
                    | _ =>
                      let rNm ← freshMoveTmp "dref"
                      registerMoveLocal rNm refTy
                      pure (rNm, [CppStmt.decl refTy rNm (.expr (moveLValToExpr lv'))])
                  let body ← emitMoveAssignGen clsCanon (.var dref) (.var dref) true
                    (.var sref) (.var sref) markSrcDead? none fuel
                  let guard := CppStmt.ifStmt
                    (.binary .ne (.unary .addrOf (.var dref)) (.unary .addrOf (.var sref)))
                    (.block body) none
                  return bindDst ++ bindSrc ++ [guard]
                let rhs' ← finishLoweredStdMove true fuel src'
                let tmp ← freshMoveTmp "lrhs"
                registerMoveLocal tmp valTy
                let assignStmts ← emitMoveAssignToLVal valTy clsCanon lv' tmp fuel
                return [.decl valTy tmp (.expr rhs')] ++ assignStmts
            let rhs' ← lowerMoveExpr true fuel rhs
            let tmp ← freshMoveTmp "lrhs"
            registerMoveLocal tmp valTy
            let assignStmts ← emitMoveAssignToLVal valTy clsCanon lv' tmp fuel
            return [.decl valTy tmp (.expr rhs')] ++ assignStmts
    let rhs' ← lowerMoveExpr true fuel rhs
    pure [.assign lv' none rhs']

  /-- Lower `__cpp_placement_move<elemTy>(dstE, srcE)` into in-place move-construction. -/
  private partial def lowerPlacementMoveStmt (fuel : Nat) (elemTy : QualType)
      (dstE srcE : CppExpr) : MoveLowerM (List CppStmt) := do
    let st ← get
    let dstE' ← lowerMoveExpr false fuel dstE
    let plainTy := { stripRValRefType elemTy.stripRef with isConst := false }
    let pmd ← freshMoveTmp "pmd"
    let refTy := QualType.plain (.ref plainTy)
    registerMoveLocal pmd refTy
    let bindDst := CppStmt.decl refTy pmd (.expr dstE')
    let srcInner := match srcE with
      | .stdMove sub0 => peelStdMove sub0
      | other => other
    match classNameOfQualType? st.sym plainTy with
    | some clsCanon =>
      match srcInner with
      | .var srcNm =>
        let stNow ← get
        if let some lty := stNow.localTys.get? srcNm then
          if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
            throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
        let srcIsRef := (stNow.localTys.get? srcNm).any (·.isRef)
        let skipDead := srcIsRef || stNow.addrTakenLocals.contains srcNm
        let mv ← emitMoveConstructGen plainTy clsCanon (.var pmd) (.var pmd) true
          (.var srcNm) (.var srcNm) none (if skipDead then none else some srcNm) fuel
        pure (bindDst :: mv)
      | _ =>
        let src' ← lowerMoveExpr false fuel srcInner
        let stNow ← get
        if let some vTy := inferMoveExprTy stNow src' then
          if vTy.isConst then
            throw s!"cannot std::move from const '{ppQualType vTy}'"
        if let some (sref, bindSrc, markSrcDead?) ← bindMemMoveSrcRef? plainTy src' then
          let mv ← emitMoveConstructGen plainTy clsCanon (.var pmd) (.var pmd) true
            (.var sref) (.var sref) none markSrcDead? fuel
          pure ([bindDst] ++ bindSrc ++ mv)
        else match exprToMoveLValSt? stNow src' with
          | some srcLv =>
            let mv ← emitMoveConstructGen plainTy clsCanon (.var pmd) (.var pmd) true
              src' srcLv none none fuel
            pure (bindDst :: mv)
          | none =>
            if let some (bindB, bE, bLv) ← materializePrvalFieldSrc? src' then
              let mv ← emitMoveConstructGen plainTy clsCanon (.var pmd) (.var pmd) true
                bE bLv none none fuel
              pure ([bindDst] ++ bindB ++ mv)
            else
              let tmp ← freshMoveTmp "pmv"
              registerMoveLocal tmp plainTy
              let bindT := CppStmt.decl plainTy tmp (.expr src')
              let mv ← emitMoveConstructGen plainTy clsCanon (.var pmd) (.var pmd) true
                (.var tmp) (.var tmp) none (some tmp) fuel
              pure ([bindDst, bindT] ++ mv)
    | none =>
      let src' ← lowerMoveExpr true fuel srcInner
      pure [bindDst, .assign (.var pmd) none src']

  private partial def lowerMoveStmt (fuel : Nat) (s : CppStmt) : MoveLowerM (List CppStmt) := do
    let st ← get
    match s with
    | .empty => pure [.empty]
    | .block ss => pure [.block (← lowerMoveStmtList fuel ss)]
    | .decl rawTy nm init =>
      MonadExcept.ofExcept (checkLocalVarMoveRules st.sym nm rawTy)
      let ty := stripRValRefType rawTy
      if !ty.isAnyRef then
        if let some clsCanon := classNameOfQualType? st.sym ty then
          let dstIsMem :=
            (st.sym.classes.get? clsCanon).any (fun ci => ci.kind == .memOnly) ||
            st.addrTakenLocals.contains nm
          let moveSrc? : Option CppExpr := match init with
            | .expr (.stdMove inner) => some (peelStdMove inner)
            | .expr (.call [fn] _ [.stdMove inner]) =>
              if isMoveCtorHelper? st.sym fn == some clsCanon then some (peelStdMove inner)
              else none
            | .ctorArgs [.call [ctorMangled] _ [.stdMove inner]] =>
              match findCtorByMangled st.sym ctorMangled with
              | some (_, cinfo) =>
                if isMoveCtorSig st.sym clsCanon cinfo.params then some (peelStdMove inner)
                else none
              | none => none
            | .expr (.field b f) =>
              if (exprToMoveLValSt? st (.field b f)).isNone then some (.field b f)
              else none
            | _ => none
          if let some inner := moveSrc? then
            let emitMoveIntoTarget (tgtNm : String) (tgtIsMem : Bool) :
                MoveLowerM (List CppStmt) := do
              match inner with
              | .var srcNm =>
                let srcIsRef := (st.localTys.get? srcNm).any (·.isRef)
                let markDead? :=
                  if srcIsRef || st.addrTakenLocals.contains srcNm then none else some srcNm
                emitMoveConstructGen ty clsCanon (.var tgtNm) (.var tgtNm) tgtIsMem
                  (.var srcNm) (.var srcNm) (some tgtNm) markDead? fuel
              | _ =>
                let sub' ← lowerMoveExpr false fuel inner
                let stNow ← get
                if let some vTy := inferMoveExprTy stNow sub' then
                  if vTy.isConst then
                    throw s!"cannot std::move from const '{ppQualType vTy}'"
                if let some (sref, bindSrc, _) ← bindMemMoveSrcRef? ty sub' then
                  let mv ← emitMoveConstructGen ty clsCanon (.var tgtNm) (.var tgtNm) tgtIsMem
                    (.var sref) (.var sref) (some tgtNm) none fuel
                  pure (bindSrc ++ mv)
                else match exprToMoveLValSt? stNow sub' with
                  | some srcLv =>
                    emitMoveConstructGen ty clsCanon (.var tgtNm) (.var tgtNm) tgtIsMem
                      sub' srcLv (some tgtNm) none fuel
                  | none =>
                    if let some (bindB, bE, bLv) ← materializePrvalFieldSrc? sub' then
                      let mv ← emitMoveConstructGen ty clsCanon (.var tgtNm) (.var tgtNm) tgtIsMem
                        bE bLv (some tgtNm) none fuel
                      pure (bindB ++ mv)
                    else
                      pure [.decl ty tgtNm (.expr sub')]
            let resStmts ←
              if (collectReadVarsInExpr inner).contains nm then
                let shad ← freshMoveTmp "shad"
                let isMemOnly := (st.sym.classes.get? clsCanon).any (·.kind == .memOnly)
                if dstIsMem && !isMemOnly then
                  modify fun s => { s with addrTakenLocals := s.addrTakenLocals.insert shad }
                let stage1 ← emitMoveIntoTarget shad dstIsMem
                let mcUsesThis := ((st.mt.specs.get? clsCanon).bind (·.moveCtorDecl)).any fun mc =>
                  (mc.body.getD []).any stmtHasBareThisEscape ||
                    mc.inits.any (fun mi => mi.args.any exprHasBareThisEscape)
                let stage2 ←
                  if dstIsMem && mcUsesThis then
                    emitMoveConstructGen ty clsCanon (.var nm) (.var nm) dstIsMem
                      (.var shad) (.var shad) (some nm) (some shad) fuel
                  else if dstIsMem then
                    pure ([.decl ty nm .zeroInit] ++
                      emitMemberwiseTransfer st.sym (.var nm) (.var shad) clsCanon ++
                      [mkMarkDead shad])
                  else
                    pure [.decl ty nm (.expr (.var shad)), mkMarkDead shad]
                pure (stage1 ++ stage2)
              else
                emitMoveIntoTarget nm dstIsMem
            registerMoveLocal nm ty
            return resStmts
          if let .ctorArgs [.call [ctorMangled] _ [prvalArg]] := init then
            if let some (_, cinfo) := findCtorByMangled st.sym ctorMangled then
              if isMoveCtorSig st.sym clsCanon cinfo.params then
                let arg' ← lowerMoveExpr true fuel prvalArg
                registerMoveLocal nm ty
                return [.decl ty nm (.expr arg')]
          if let .expr rhs := init then
            if isSpanElemExpr rhs || (exprRetRefTy? st rhs).isSome then
              if (st.sym.classes.get? clsCanon).any (fun ci => ci.kind matches .sroa _) then
                let rhs' ← lowerMoveExpr false fuel rhs
                let cref ← freshMoveTmp "cref"
                let crefTy := QualType.plain (.ref { ty.stripRef with isConst := true })
                registerMoveLocal cref crefTy
                registerMoveLocal nm ty
                let xfer := emitMemberwiseTransfer st.sym (.var nm) (.var cref) clsCanon
                return [.decl crefTy cref (.expr rhs'), .decl ty nm .zeroInit] ++ xfer
        if stdTyNeedsRaiiDtor st.sym ty then
          if let .expr (.stdMove inner0) := init then
            if let .var srcNm := peelStdMove inner0 then
              if let some lty := st.localTys.get? srcNm then
                if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
                  throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
              let srcIsRef := (st.localTys.get? srcNm).any (·.isRef)
              let keepLive := st.addrTakenLocals.contains srcNm
              let deadSrc := if srcIsRef then [] else [mkMarkDead srcNm]
              let liveSrc := if !srcIsRef && keepLive then [mkMarkLive srcNm] else []
              let plainTy := { ty with isConst := false }
              let clrSrc ← emitClearMovedStdSrc plainTy srcNm
              if srcNm == nm then
                let shad ← freshMoveTmp "shad"
                registerMoveLocal shad ty
                registerMoveLocal nm ty
                return (deadSrc ++ [.decl ty shad (.expr (.var srcNm))] ++ clrSrc ++ liveSrc ++
                  [.decl ty nm (.expr (.var shad)), mkMarkDead shad])
              else
                registerMoveLocal nm ty
                return (deadSrc ++ [.decl ty nm (.expr (.var srcNm))] ++ clrSrc ++ liveSrc)
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← lowerMoveExpr (!ty.isRef) fuel e))
        | .ctorArgs as =>
          let mut out : List CppExpr := []
          for a in as do
            let cFlag := !(a matches .call _ _ _)
            out := out ++ [← lowerMoveExpr cFlag fuel a]
          pure (CppInitVal.ctorArgs out)
      registerMoveLocal nm ty
      pure [.decl ty nm init']
    | .assign (.var dstNm) none rhs =>
      if let some lty := st.localTys.get? dstNm then
        if stdTyNeedsRaiiDtor st.sym lty then
          if let .stdMove inner0 := rhs then
            if peelStdMove inner0 == .var dstNm then return []
          if rhs == .var dstNm then return []
          let valTy := { lty.stripRef with isConst := false }
          let rhs' ← lowerMoveExpr true fuel rhs
          let tmp ← freshMoveTmp "arhs"
          registerMoveLocal tmp valTy
          return [
            .decl valTy tmp (.expr rhs'),
            .exprStmt (.stdCall "__cpp_std_dtor" [valTy] [.var dstNm]),
            .assign (.var dstNm) none (.var tmp),
            mkMarkDead tmp,
            mkMarkLive dstNm
          ]
        if let some clsCanon := classNameOfQualType? st.sym lty.stripRef then
          if let some ci := st.sym.classes.get? clsCanon then
            let isCopyLVal :=
              !ci.isMoveOnly && !ci.hasDeletedCopyAssign && (!ci.needsDtor || ci.hasCopyAssign) &&
              isSyntacticLValIn st.sym st.enclosingClass? st.thisIsConst st.localTys rhs
            let deferToCopy := isCopyAssignableRaiiRegHandle ci && !ci.hasMoveAssign
            if !isCopyLVal && !deferToCopy &&
               (ci.hasMoveAssign || ci.isMoveOnly || ci.needsDtor ||
                st.mt.deletedMoveAssign.contains clsCanon) then
              return ← lowerMoveAssignVar fuel dstNm lty clsCanon ci rhs
            if isCopyLVal && (isSpanElemExpr rhs || (exprRetRefTy? st rhs).isSome) &&
                (ci.kind matches .sroa _) then
              let rhs' ← lowerMoveExpr false fuel rhs
              let cref ← freshMoveTmp "cref"
              let crefTy := QualType.plain (.ref { lty.stripRef with isConst := true })
              registerMoveLocal cref crefTy
              let xfer := emitMemberwiseTransfer st.sym (.var dstNm) (.var cref) clsCanon
              return .decl crefTy cref (.expr rhs') :: xfer
      let rhs' ← lowerMoveExpr true fuel rhs
      pure [.assign (.var dstNm) none rhs']
    | .assign lv none rhs => lowerMoveAssignLVal fuel lv rhs
    | .assign lv op? rhs =>
      pure [.assign (← lowerMoveLVal fuel lv) op? (← lowerMoveExpr false fuel rhs)]
    | .incDec lv isInc =>
      pure [.incDec (← lowerMoveLVal fuel lv) isInc]
    | .exprStmt (.stdMove inner0) =>
      match peelStdMove inner0 with
      | .var _ => pure []
      | inner =>
        let e' ← lowerMoveExpr false fuel inner
        match e' with
        | .var _ | .intLit 0 .none true => pure []
        | _ => pure [.exprStmt e']
    | .exprStmt (.cast ty (.stdMove inner0)) =>
      match peelStdMove inner0 with
      | .var vNm =>
        if ty.ty == .void then pure []
        else
          MonadExcept.ofExcept
            (checkCastMoveSafety st.sym st.enclosingClass? st.thisIsConst st.localTys ty (.var vNm))
          pure [.exprStmt (.cast (stripRValRefType ty) (.var vNm))]
      | inner =>
        let e' ← lowerMoveExpr false fuel (.cast ty inner)
        pure [.exprStmt e']
    | .exprStmt (.stdCall "__cpp_placement_move" [elemTy] [dstE, srcE]) =>
      lowerPlacementMoveStmt fuel elemTy dstE srcE
    | .exprStmt e =>
      let e' ← lowerMoveExpr false fuel e
      match e' with
      | .intLit 0 .none true => pure []
      | _ => pure [.exprStmt e']
    | .callStmt [] [fn] isG [arg] =>
      -- Standalone `UniquePtr<T>(std::move(up));` / `C(prval);` -> construct & destroy in block!
      if (isMoveCtorHelper? st.sym fn).isSome then
        let (pre, _, _) ← withIsolatedMovePre (lowerMoveExpr false fuel (.call [fn] isG [arg]))
        return if pre.isEmpty then [] else [.block pre]
      validateCallTargetMoveOnly st fn [arg]
      let fn' :=
        rewriteFnPtrSentinelAfterStrip st.sym st.enclosingClass? st.thisIsConst st.localTys
          fn [arg]
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn [arg]
      let arg' ← lowerMoveExpr (flags.headD false) fuel arg
      pure [.callStmt [] [fn'] isG [arg']]
    | .callStmt tgts [fn] isG args =>
      validateCallTargetMoveOnly st fn args
      let fn' :=
        rewriteFnPtrSentinelAfterStrip st.sym st.enclosingClass? st.thisIsConst st.localTys
          fn args
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn args
      let mut args' : List CppExpr := []
      for (a, cFlag) in args.zip flags do
        args' := args' ++ [← lowerMoveExpr cFlag fuel a]
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          MonadExcept.ofExcept (checkLocalVarMoveRules st.sym nm dty)
          let dty' := stripRValRefType dty
          registerMoveLocal nm dty'
          tgts' := tgts' ++ [.decl dty' nm]
        | .lval lv =>
          tgts' := tgts' ++ [.lval (← lowerMoveLVal fuel lv)]
      pure [.callStmt tgts' [fn'] isG args']
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM (lowerMoveExpr false fuel)
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          MonadExcept.ofExcept (checkLocalVarMoveRules st.sym nm dty)
          let dty' := stripRValRefType dty
          registerMoveLocal nm dty'
          tgts' := tgts' ++ [.decl dty' nm]
        | .lval lv =>
          tgts' := tgts' ++ [.lval (← lowerMoveLVal fuel lv)]
      pure [.callStmt tgts' fn isG args']
    | .retStmt [.stdMove inner0] =>
      let inner := peelStdMove inner0
      if st.retTy.isRef then
        return [.retStmt [← lowerMoveExpr false fuel inner]]
      match inner with
      | .var srcNm =>
        if let some lty := st.localTys.get? srcNm then
          if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
            throw s!"cannot std::move from const variable '{prettyMovedVarName srcNm}'"
          let valTy := stripRValRefType lty.stripRef
          if let some clsCanon := classNameOfQualType? st.sym valTy then
            if let some ci := st.sym.classes.get? clsCanon then
              if st.mt.deletedMoveCtor.contains clsCanon ||
                 hasDeletedMoveCtor st.sym clsCanon ci ||
                 ((ci.isMoveOnly || ci.needsDtor) && !ci.hasMoveCtor) then
                throw (s!"cannot move-return class '{clsCanon}' " ++
                  "(move constructor is deleted or unavailable)")
            if !lty.isRef && !st.addrTakenLocals.contains srcNm then
              -- Non-address-taken owned local: NRVO transfer directly into return slot
              return [mkMarkDead srcNm, .retStmt [.var srcNm]]
            else
              -- Lvalue reference `T & r` OR address-taken local `p`: invoke move constructor /
              -- empty `srcNm` BEFORE scope-exit destructors run (e.g., `Resetter r(&p)`)!
              let dstIsMem := (st.sym.classes.get? clsCanon).any fun ci => ci.kind == .memOnly
              let tmp ← freshMoveTmp "retmv"
              registerMoveLocal tmp valTy
              let markSrcDead? :=
                if lty.isRef || st.addrTakenLocals.contains srcNm then none else some srcNm
              let stmts ← emitMoveConstructGen valTy clsCanon (.var tmp) (.var tmp) dstIsMem
                (.var srcNm) (.var srcNm) (some tmp) markSrcDead? fuel
              return stmts ++ [mkMarkDead tmp, .retStmt [.var tmp]]
          if stdTyNeedsRaiiDtor st.sym valTy then
            let plainTy := { valTy with isConst := false }
            let tmp ← freshMoveTmp "retmv"
            registerMoveLocal tmp plainTy
            let keepLive := st.addrTakenLocals.contains srcNm
            let deadSrc := if lty.isRef then [] else [mkMarkDead srcNm]
            let clrSrc ← emitClearMovedStdSrc plainTy srcNm
            let liveSrc := if !lty.isRef && keepLive then [mkMarkLive srcNm] else []
            return deadSrc ++ [.decl plainTy tmp (.expr (.var srcNm))] ++ clrSrc ++ liveSrc ++
              [mkMarkDead tmp, .retStmt [.var tmp]]
        pure [.retStmt [.var srcNm]]
      | _ =>
        let e' ← lowerMoveExpr true fuel (.stdMove inner)
        pure [.retStmt [e']]
    | .retStmt vs =>
      let cFlag := !st.retTy.isRef
      pure [.retStmt (← vs.mapM (lowerMoveExpr cFlag fuel))]
    | .ifStmt c t e? =>
      let (cPre, cTemps, c') ← withIsolatedMovePre (lowerMoveExpr false fuel c)
      let t' ← lowerMoveSingleBlock fuel t
      let e'? ← e?.mapM (lowerMoveSingleBlock fuel)
      if cPre.isEmpty && cTemps.isEmpty then
        pure [.ifStmt c' t' e'?]
      else if cTemps.isEmpty then
        for p in cPre do emitMovePre p
        pure [.ifStmt c' t' e'?]
      else
        let condVar ← freshMoveTmp "ifc"
        let declC := CppStmt.decl (QualType.plain .bool) condVar (.expr (.boolLit false))
        let evalBlk := CppStmt.block (cPre ++ [.assign (.var condVar) none c'])
        pure [declC, evalBlk, .ifStmt (.var condVar) t' e'?]
    | .whileStmt c b =>
      let (cPre, _, c') ← withIsolatedMovePre (lowerMoveExpr false fuel c)
      let b' ← lowerMoveSingleBlock fuel b
      pure [← buildMoveHoistedWhileStmt cPre c' b']
    | .doWhileStmt b c =>
      let b' ← lowerMoveSingleBlock fuel b
      let (cPre, _, c') ← withIsolatedMovePre (lowerMoveExpr false fuel c)
      pure [← buildMoveHoistedDoWhileStmt b' cPre c']
    | .forStmt i? c? st? b =>
      let savedLocs := st.localTys
      let i'? ← match i? with
        | none => pure none
        | some (.block ss) =>
          let mut iOut : List CppStmt := []
          for s0 in ss do
            let (p, ts, xs) ← withIsolatedMovePre (lowerMoveStmt fuel s0)
            iOut := iOut ++ p ++ xs ++ emitLiveTempCleanups (filterNonExtendedTemps s0 xs ts)
          pure (some (match iOut with | [one] => one | many => .block many))
        | some s0 =>
          let (p, ts, xs) ← withIsolatedMovePre (lowerMoveStmt fuel s0)
          let all := p ++ xs ++ emitLiveTempCleanups (filterNonExtendedTemps s0 xs ts)
          pure (some (match all with | [one] => one | many => .block many))
      let (cPre, _, c'?) ← withIsolatedMovePre (c?.mapM (lowerMoveExpr false fuel))
      let st'? ← match st? with
        | none => pure none
        | some stS =>
          let (p, ts, xs) ← withIsolatedMovePre (lowerMoveStmt fuel stS)
          let all := p ++ xs ++ emitLiveTempCleanups (filterNonExtendedTemps stS xs ts)
          pure (some (match all with | [one] => one | many => .block many))
      let b' ← lowerMoveSingleBlock fuel b
      modify fun s0 => { s0 with localTys := savedLocs }
      pure [← buildMoveHoistedForStmt i'? cPre c'? st'? b']
    | .switchStmt sc arms =>
      let (scPre, scTemps, sc') ← withIsolatedMovePre (lowerMoveExpr false fuel sc)
      let arms' ← arms.mapM fun a => do
        pure { a with body := ← lowerMoveStmtList fuel a.body }
      if scPre.isEmpty && scTemps.isEmpty then
        pure [.switchStmt sc' arms']
      else if scTemps.isEmpty then
        for p in scPre do emitMovePre p
        pure [.switchStmt sc' arms']
      else
        let sv ← freshMoveTmp "swv"
        let declS := CppStmt.decl (QualType.plain CppType.i64) sv (.expr (.intLit 0 .ll true))
        let evalBlk := CppStmt.block (scPre ++ [.assign (.var sv) none
          (.staticCast (QualType.plain CppType.i64) sc')])
        pure [declS, evalBlk, .switchStmt (.var sv) arms']
    | .labelStmt l inner =>
      -- [P0-8]: Lower `inner` directly (preserving `st.localTys` in enclosing block!) while
      -- isolating `pre` after label `l:` so jumps to `l:` execute `inner`'s prelude.
      let (pre, temps, ss) ← withIsolatedMovePre (lowerMoveStmt fuel inner)
      let post := emitLiveTempCleanups (filterNonExtendedTemps inner ss temps)
      match pre ++ ss ++ post with
      | [] => pure [.labelStmt l .empty]
      | h :: tl => pure (.labelStmt l h :: tl)
    | .assumeStmt c => pure [.assumeStmt (← lowerMoveExpr false fuel c)]
    | .checkStmt c ln => pure [.checkStmt (← lowerMoveExpr false fuel c) ln]
    | .assertStmt c ln => pure [.assertStmt (← lowerMoveExpr false fuel c) ln]
    | .staticAssertStmt c msg => pure [.staticAssertStmt (← lowerMoveExpr false fuel c) msg]
    | other => pure [other]
end

/-- Lower constructor member-initializer list in strict `ci.fields` declaration order into
statements targeting `this->field`, returning `(initStmts, suppressMarkerInits)`. -/
private def lowerCtorInitsInDeclOrder (cd : ClassDecl) (ci : ClassInfo)
    (inits : List MemberInit) : MoveLowerM (List CppStmt × List MemberInit) := do
  let st ← get
  let dstIsMem := ci.kind == .memOnly
  let mut out : List CppStmt := []
  let mut markers : List MemberInit := []
  for fi in ci.fields do
    if fi.name == "__vtag" then
      continue
    markers := markers ++ [{ fieldName := fi.name, args := [] }]
    let mi? := inits.find? (·.fieldName == fi.name)
    let defE? := (cd.fieldDefaults.find? (·.1 == fi.name)).map (·.2)
    let fDstE := CppExpr.arrow .thisExpr fi.name
    let fDstLv := CppLVal.arrow .thisExpr fi.name
    match nonUnionClassOfQualType? st.sym fi.ty with
    | some subCls =>
      let some subCi := st.sym.classes.get? subCls
        | throw s!"unknown member class '{subCls}'"
      let fStmts ← emitOneClassFieldInit none fi.ty subCls subCi fDstE fDstLv dstIsMem
        mi? defE? 16
      out := out ++ fStmts
      if fi.name == "__base" then
        out := out ++ emitDerivedVtagStmt st.sym ci .thisExpr dstIsMem
    | none =>
      let initE? := (mi?.bind (·.args.head?)).orElse fun () => defE?
      if let some ie := initE? then
        let (preI, tempsI, ie') ← withIsolatedMovePre (lowerMoveExpr true 16 ie)
        out := out ++ preI ++ [.assign fDstLv none ie'] ++ emitLiveTempCleanups tempsI
  pure (out, markers)

/-- Lower parameters of a function/method: strips `.rvalRef` (`T &&` -> owned value `T`), and for
any owned RAII parameter `p` (with `ci.needsDtor`), binds `Cls p = p__mvin;` at the start of `body`
so Pass 4 (`insertRaiiDtors`) + `pruneMovedDtors` automatically manages `p`'s lifetime! -/
private def prepareOwnedParamsAndBody (sym : SymbolTable) (mt : MoveTable)
    (params : List ParamDecl) (body? : Option (List CppStmt))
    (enclosingClass? : Option String := none) (retTy : QualType := QualType.plain .void)
    (ctorInitInfo? : Option (ClassDecl × ClassInfo × List MemberInit) := none)
    (thisIsConst : Bool := false) (fnName? : Option String := none) :
    Except String (List ParamDecl × Option (List CppStmt) × List MemberInit) := do
  let mut newParams : List ParamDecl := []
  let mut initLocs : Std.HashMap String QualType := {}
  let mut prolog : List CppStmt := []
  let mut ownedRaiiParams : Std.HashSet String := {}
  for (idx, p) in (List.range params.length).zip params do
    let valTy := stripRValRefType p.ty
    let defVal' := p.defaultVal.map (rewriteFnRefSentinelsInExpr sym)
    let needsOwnedDtor : Bool :=
      if valTy.isAnyRef then false
      else if stdTyNeedsRaiiDtor sym valTy then true
      else match classNameOfQualType? sym valTy with
        | some cls => (sym.classes.get? cls).any (·.needsDtor)
        | none => false
    let effName? : Option String :=
      match p.name with
      | some nm => some nm
      | none => if body?.isSome && needsOwnedDtor then some s!"__cpp_unm_{idx}" else none
    match body?, effName? with
    | some _, some pNm =>
      initLocs := initLocs.insert pNm valTy
      if needsOwnedDtor then
        ownedRaiiParams := ownedRaiiParams.insert pNm
        let inNm := s!"{pNm}__mvin"
        newParams := newParams ++ [{ p with ty := valTy, name := some inNm, defaultVal := defVal' }]
        prolog := prolog ++ [.decl valTy pNm (.expr (.var inNm))]
      else
        newParams := newParams ++ [{ p with ty := valTy, defaultVal := defVal' }]
    | _, _ =>
      newParams := newParams ++ [{ p with ty := valTy, defaultVal := defVal' }]
  match body? with
  | none =>
    let origInits := ((ctorInitInfo?.map (·.2.2)).getD []).map fun mi =>
      { mi with args := mi.args.map (rewriteFnRefSentinelsInExpr sym) }
    pure (newParams, none, origInits)
  | some body =>
    let sc : PrepScope := match enclosingClass?.bind sym.classes.get? with
      | some ci => prepScopeForClass sym ci
      | none => match fnName? with | some fn => prepScopeForFn sym fn | none => {}
    let addrTaken := collectAddrTakenInStmts sym body true sc initLocs
    let st0 : MoveLowerState := {
      sym, mt, enclosingClass?, thisIsConst, retTy
      localTys := initLocs, addrTakenLocals := addrTaken
    }
    let ((initStmts, remInits, body'), _) ← (do
      let (iSs, rem) ← match ctorInitInfo? with
        | some (cd, ci, inits) =>
          let needsLower :=
            inits.any (fun mi => mi.args.any (ctorInitNeedsLowering sym ownedRaiiParams)) ||
            cd.fieldDefaults.any fun (fnm, defE) =>
              !inits.any (·.fieldName == fnm) && ctorInitNeedsLowering sym ownedRaiiParams defE
          if needsLower then lowerCtorInitsInDeclOrder cd ci inits
          else
            let rem' : List MemberInit := inits.map fun (mi : MemberInit) =>
              { mi with args := mi.args.map (rewriteFnRefSentinelsInExpr sym) }
            pure ([], rem')
        | none => pure ([], [])
      let b' ← lowerMoveStmtList 16 body
      pure (iSs, rem, b')).run st0
    pure (newParams, some (prolog ++ initStmts ++ body'), remInits)

/-- Pre-RAII move lowering entry point: validates signature move rules, checks user
`operator=(T &&)` bodies, expands move constructions / move assignments / `std::move` transfers,
and strips all `.rvalRef` types into pure value/SROA ownership. -/
def checkAndLowerMoves (hooks : ResolveHooks) (sym0 : SymbolTable) (mt0 : MoveTable)
    (unit0 : CppUnit) : Except String (CppUnit × SymbolTable) := do
  checkUnitSigMoveRules sym0 unit0
  let mt ← checkMoveAssignBodies hooks sym0 unit0 mt0
  let copyClasses := unit0.decls.filterMap fun
    | .classDecl cd => if !cd.isForwardDecl then some cd else none
    | _ => none
  let ct0 ← collectCopySpecs sym0 copyClasses
  let ct1 ← checkCopyAssignBodies hooks sym0 unit0 ct0
  let mut ctSpecs := ct1.specs
  for (cls, spec) in ct1.specs.toList do
    if let some aop := spec.copyAssignDecl then
      if let some body := aop.body then
        let (_, loweredBody?, _) ←
          prepareOwnedParamsAndBody sym0 mt [aop.param] (some body) (some cls)
            (QualType.plain .void) none false
        ctSpecs := ctSpecs.insert cls {
          spec with copyAssignDecl := some { aop with body := loweredBody? }
        }
  let mut sym := sym0
  let mut outDecls : List CppDecl := []
  for d in unit0.decls do
    match d with
    | .fnDecl fd =>
      let (ps', body'?, _) ←
        prepareOwnedParamsAndBody sym0 mt fd.params fd.body none fd.retTy none false (some fd.name)
      let ret' := stripRValRefType fd.retTy
      outDecls := outDecls ++ [.fnDecl { fd with retTy := ret', params := ps', body := body'? }]
    | .classDecl cd =>
      if cd.isForwardDecl then
        outDecls := outDecls ++ [d]
      else
        let ci? := sym0.classes.get? cd.name
        let keptCtors ← cd.ctors.filterMapM fun c => do
          if isMoveCtorSig sym0 cd.name c.params then
            pure none
          else
            let initInfo? := ci?.map fun ci => (cd, ci, c.inits)
            let (ps', body'?, remInits) ←
              prepareOwnedParamsAndBody sym0 mt c.params c.body (some cd.name)
                (QualType.plain .void) initInfo? false
            pure (some { c with params := ps', inits := remInits, body := body'? })
        let meths' ← cd.methods.mapM fun m => do
          let enc? := if m.isStatic then none else some cd.name
          let thisC := !m.isStatic && m.isConst
          let (ps', body'?, _) ←
            prepareOwnedParamsAndBody sym0 mt m.params m.body enc? m.retTy none thisC
          let ret' := stripRValRefType m.retTy
          pure { m with retTy := ret', params := ps', body := body'? }
        let dtor' ← cd.dtor.mapM fun dt => do
          let (_, body'?, _) ←
            prepareOwnedParamsAndBody sym0 mt [] dt.body (some cd.name)
              (QualType.plain .void) none false
          pure { dt with body := body'? }
        if let some ci := ci? then
          let filteredCtorInfos := (ci.ctors.filter fun c =>
            !isMoveCtorSig sym0 cd.name c.params).map fun c =>
              { c with params := c.params.map fun p => { p with ty := stripRValRefType p.ty } }
          let mut updMethMap : Std.HashMap String (List MethodInfo) := {}
          for (mnm, mis) in ci.methods.toList do
            let mis' := mis.map fun mi => {
              mi with
              retTy := stripRValRefType mi.retTy
              params := mi.params.map fun p => { p with ty := stripRValRefType p.ty }
            }
            updMethMap := updMethMap.insert mnm mis'
          let fldsInfo' := ci.fields.map fun f => { f with ty := stripRValRefType f.ty }
          sym := {
            sym with
            classes := sym.classes.insert cd.name
              { ci with fields := fldsInfo', ctors := filteredCtorInfos, methods := updMethMap }
          }
        let fDefs' := cd.fieldDefaults.map fun (fnm, e) => (fnm, rewriteFnRefSentinelsInExpr sym0 e)
        let flds' := cd.fields.map fun f => { f with ty := stripRValRefType f.ty }
        outDecls := outDecls ++ [.classDecl {
          cd with
          fields := flds', fieldDefaults := fDefs'
          ctors := keptCtors, methods := meths', dtor := dtor', assignOps := []
        }]
    | .constTable td =>
      let td' := {
        td with
        elemTy := stripRValRefType td.elemTy
        init := td.init.map (rewriteFnRefSentinelsInExpr sym0)
      }
      outDecls := outDecls ++ [.constTable td']
    | other =>
      outDecls := outDecls ++ [other]
  -- Strip `.rvalRef` across all `fnByMangled` and `typedefs` entries
  let strippedByMangled := sym.fnByMangled.toList.foldl (fun m (k, fi) =>
    m.insert k {
      fi with
      retTy := stripRValRefType fi.retTy
      params := fi.params.map fun p => { p with ty := stripRValRefType p.ty }
    }) ({} : Std.HashMap String FnInfo)
  let strippedTypedefs := sym.typedefs.toList.foldl (fun m (k, qt) =>
    m.insert k (stripRValRefType qt)) ({} : Std.HashMap String QualType)
  let symMid : SymbolTable := {
    sym with fnByMangled := strippedByMangled, typedefs := strippedTypedefs
  }
  for d in outDecls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        if let some spec := ctSpecs.get? cd.name then
          if let some loweredCc := cd.ctors.find? (isUserCopyCtorDecl cd.name) then
            ctSpecs := ctSpecs.insert cd.name { spec with copyCtorDecl := some loweredCc }
  let ct : CopyTable := { ct1 with specs := ctSpecs }
  synthesizeAndLowerCopies symMid ct { decls := outDecls }

end LeanQbe.T.Frontend.C0.Cpp
