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
* `checkMoveUseAfterMove`: path-sensitive linear ownership dataflow pass rejecting any read,
  method call, dereference, subscript, or repeated move of a moved-from or conditionally
  moved-from variable (unless reassigned first), including 2-pass loop back-edge checking and
  shadowing-safe scope restoration.
* `lowerMovesPreRaii` + `pruneMovedDtors`: lowers `T &&`, move constructors, and move assignment
  to pure Extended C0 (zero IR changes!), suppressing RAII destructors on statically moved-from
  locals and guarding destructors on conditionally moved-from locals.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Move-Constructor & Move-Assignment Collection (`collectMoveSemantics`) -/

private def resolveAssignOpsInCls (sym : SymbolTable) (cd : ClassDecl) :
    Except String ClassDecl := do
  let some ci := sym.classes.get? cd.name | return cd
  let us := (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }
  let aops' ← cd.assignOps.mapM fun aop => do
    let rRet ← resolveTypeInScope sym ci.nsPath us aop.retTy
    let rParamTy ← resolveTypeInScope sym ci.nsPath us aop.param.ty
    pure { aop with retTy := rRet, param := { aop.param with ty := rParamTy } }
  pure { cd with assignOps := aops' }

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
        -- [P1-5] & [P1-6]: Reject unsupported custom copy/other `operator=` and
        -- declared-but-undefined move ctors / move assignments fail-closed!
        for aop in cd'.assignOps do
          if isCopyAssignParam sym0 cd'.name aop.param then
            if !aop.isDeleted && !aop.isDefaulted then
              throw (s!"user-defined copy assignment '{cd'.name}::operator=' is unsupported " ++
                s!"in C++0 (use '= default', '= delete', or 'operator=({cd'.name} &&)')")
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

  -- Fixpoint over subobject fields to propagate `isMoveOnly` / `hasMoveCtor` / `hasMoveAssign`
  let mut sym := sym0
  let mut delMoveCtorSet : Std.HashSet String := {}
  let mut delMoveAssignSet : Std.HashSet String := {}
  let rounds := classList.length + 2
  for _ in [:rounds] do
    let mut changed := false
    for cd in classList do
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

      let delCopyCtor : Bool :=
        (expCopyCtor?.any (·.isDeleted)) ||
        (expCopyCtor?.isNone &&
          (expMoveCtor?.isSome || expMoveAssign?.isSome || anyFieldMoveOnly || ci.needsDtor))
      let delCopyAssign : Bool :=
        (expCopyAssign?.any fun ca =>
          ca.isDeleted || (ca.isDefaulted && (ci.needsDtor || !allFieldsCanCopyAssign))) ||
        (expCopyAssign?.isNone &&
          (expMoveCtor?.isSome || expMoveAssign?.isSome || anyFieldMoveOnly || ci.needsDtor))
      let isMoveOnly := delCopyCtor || delCopyAssign

      if hasMoveCtor != ci.hasMoveCtor || hasMoveAssign != ci.hasMoveAssign ||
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
          hasMoveCtor, hasMoveAssign, isMoveOnly, hasDeletedCopyAssign := delCopyAssign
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
  if src.isLVal then
    if ci.isMoveOnly then
      throw (s!"{ctxDesc}: cannot copy move-only type '{ppQualType rty}' " ++
        "(copy constructor is deleted; use std::move(...))")
  else
    if (ci.isMoveOnly || ci.hasMoveCtor) && src.ty.stripRef.isConst then
      throw s!"{ctxDesc}: cannot move from const '{ppQualType src.ty}'"
    if hasDeletedMoveCtor sym clsCanon ci then
      throw s!"{ctxDesc}: move constructor of '{clsCanon}' is deleted"
    if ci.isMoveOnly && !ci.hasMoveCtor then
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
            if ci.isMoveOnly || ci.hasMoveAssign || ci.hasDeletedCopyAssign then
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
                if ci.isMoveOnly || ci.hasDeletedCopyAssign then
                  throw (s!"cannot copy-assign move-only type '{ppQualType lvBase}' " ++
                    "(copy assignment is deleted; use std::move(...))")
              else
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
                         subCi.hasDeletedCopyAssign then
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
                          if subCi.isMoveOnly || subCi.hasDeletedCopyAssign then
                            throw (s!"cannot copy-assign move-only field '{fld}' of type " ++
                              s!"'{ppQualType fi.ty}' (use std::move(...))")
                        else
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
                      if hasDeletedMoveCtor ctx.sym clsCanon ci then
                        throw s!"return value: move constructor of '{clsCanon}' is deleted"
                      return some (.retStmt [.stdMove (.var nm)], [])
                  | none => pure ()
                | _ => pure ()
                if ci.isMoveOnly then
                  throw (s!"cannot return lvalue of move-only type '{ppQualType ctx.retTy}' " ++
                    "by copy (use std::move on an owned local variable)")
              else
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

/-! ## 3. Static Linear Ownership & Use-After-Move Dataflow Checker (`checkMoveUseAfterMove`) -/

private def prettyMovedVarName (nm : String) : String :=
  if nm.endsWith "__iv_sz" then (nm.dropEnd 7).toString else nm

private structure MoveCheckCtx where
  sym : SymbolTable
  enclosingClass? : Option String := none
  thisIsConst : Bool := false
  retTy : QualType := QualType.plain .void
  localTys : Std.HashMap String QualType := {}
  scopeShadowed : MoveEnv := {}
  breakEnvs : List MoveEnv := []
  contEnvs : List MoveEnv := []
  inLabelEnvs : Std.HashMap String MoveEnv := {}
  outGotoEnvs : Std.HashMap String (List MoveEnv) := {}

private def recordShadowCheck (ctx : MoveCheckCtx) (env : MoveEnv) (nm : String) :
    MoveCheckCtx :=
  if ctx.scopeShadowed.contains nm then ctx
  else match env.get? nm with
    | some vOuter => { ctx with scopeShadowed := ctx.scopeShadowed.insert nm vOuter }
    | none => ctx

private def exitCheckScope (outerCtx : MoveCheckCtx) (entryEnv : MoveEnv)
    (innerCtx : MoveCheckCtx) (innerEnv : MoveEnv) (innerLabels : Std.HashSet String) :
    MoveCheckCtx × MoveEnv :=
  let snap := innerCtx.scopeShadowed
  let brk' := restoreNewExitEnvs outerCtx.breakEnvs.length innerCtx.breakEnvs snap
  let cnt' := restoreNewExitEnvs outerCtx.contEnvs.length innerCtx.contEnvs snap
  let goto' := restoreShadowedGotoMap outerCtx.outGotoEnvs innerCtx.outGotoEnvs innerLabels snap
  let outCtx := { outerCtx with breakEnvs := brk', contEnvs := cnt', outGotoEnvs := goto' }
  (outCtx, restrictMoveEnv entryEnv innerEnv snap)

private def requireVarLive (env : MoveEnv) (nm : String) : Except String Unit :=
  match env.get? nm with
  | some .moved =>
    let pnm := prettyMovedVarName nm
    throw s!"use of moved-from variable '{pnm}' (use-after-move is forbidden unless reassigned)"
  | some .maybeMoved =>
    let pnm := prettyMovedVarName nm
    throw s!"use of potentially moved-from variable '{pnm}' (moved on a conditional path)"
  | _ => pure ()

mutual
  private partial def checkMoveExpr (ctx : MoveCheckCtx) (env : MoveEnv) (consume : Bool)
      (e : CppExpr) : Except String MoveEnv := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
    | .thisExpr | .qualVar _ _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _ =>
      pure env
    | .var nm =>
      requireVarLive env nm
      pure env
    | .stdMove (.var nm) =>
      requireVarLive env nm
      if consume then
        if let some lty := ctx.localTys.get? nm then
          if lty.isConst || (lty.isAnyRef && lty.stripRef.isConst) then
            throw s!"cannot std::move from const variable '{prettyMovedVarName nm}'"
        pure (env.insert nm .moved)
      else
        pure env
    | .stdMove (.stdMove sub) =>
      checkMoveExpr ctx env consume (.stdMove sub)
    | .stdMove sub =>
      if consume then
        if let some vTy :=
            inferMoveExprTyIn ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys sub then
          if vTy.isConst then
            throw s!"cannot std::move from const '{ppQualType vTy}'"
      checkMoveExpr ctx env false sub
    | .stdCall "__cpp_ivec_moved" [] [.var nm] =>
      pure (env.insert nm .moved)
    | .cast t s | .staticCast t s | .reinterpretCast t s =>
      checkCastMoveSafety ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys t s
      checkMoveExpr ctx env false s
    | .sizeofExpr s | .unary _ s | .field s _ | .arrow s _ =>
      checkMoveExpr ctx env false s
    | .optSome _ s | .expErr _ _ s =>
      checkMoveExpr ctx env true s
    | .expOk _ _ (some s) => checkMoveExpr ctx env true s
    | .expOk _ _ none | .optNone _ => pure env
    | .binary .logand l r | .binary .logor l r =>
      let envL ← checkMoveExpr ctx env false l
      let envR ← checkMoveExpr ctx envL false r
      pure (mergeMoveEnvs envL envR)
    | .binary _ l r | .index l r | .spanMake _ l r =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, l), (false, r)]
      let env1 ← checkMoveExpr ctx env false l
      checkMoveExpr ctx env1 false r
    | .ternary c t f =>
      checkTernaryMoveSafety ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys t f
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, c), (consume, t)]
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        [(false, c), (consume, f)]
      let envC ← checkMoveExpr ctx env false c
      let envT ← checkMoveExpr ctx envC consume t
      let envF ← checkMoveExpr ctx envC consume f
      pure (mergeMoveEnvs envT envF)
    | .call [fn] _ args =>
      let flags :=
        callArgConsumeFlags ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys fn args
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (flags.zip args)
      let mut cur := env
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      if let some (skipFirst, params) :=
          lookupCallTargetParams ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            fn args then
        let checkArgs := if skipFirst then args.drop 1 else args
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          params checkArgs
      pure cur
    | .stdCall fn ts args =>
      if fn == "__cpp_min" || fn == "__cpp_max" || fn == "__cpp_clamp" then
        if let some valTy := ts.head? then
          if let some cls := classNameOfQualType? ctx.sym valTy then
            if isMoveSensitiveClass ctx.sym cls then
              throw (s!"std::{fn.drop 6} cannot copy move-only/RAII class '{cls}' by value")
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·))
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur false a
      pure cur
    | .call _ _ args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (false, ·))
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur false a
      pure cur
    | .ctorCall _ args | .tupleLit args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·))
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur true a
      pure cur
    | .callExpr callee args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, callee) :: args.map (true, ·))
      let env1 ← checkMoveExpr ctx env false callee
      let mut cur := env1
      for a in args do
        cur ← checkMoveExpr ctx cur true a
      pure cur
    | .lambda _ _ _ _ _ _ =>
      throw "internal error: unlowered lambda expression reached MoveSem"
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ =>
      throw "internal error: uninstantiated template expression reached MoveSem"
    | .methodCall obj meth args =>
      let flags := methodArgConsumeFlags ctx.sym meth args.length
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, obj) :: flags.zip args)
      let env1 ← checkMoveExpr ctx env false obj
      let mut cur := env1
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
      if let some (_, mi) := findMethodByMangled ctx.sym realM then
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          mi.params args
      pure cur
    | .arrowMethodCall ptr meth args =>
      let flags := methodArgConsumeFlags ctx.sym meth args.length
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        ((false, ptr) :: flags.zip args)
      let env1 ← checkMoveExpr ctx env false ptr
      let mut cur := env1
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      let realM := (parseVirtDispatchTag? meth).map (·.2) |>.getD meth
      if let some (_, mi) := findMethodByMangled ctx.sym realM then
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          mi.params args
      pure cur

  private partial def checkMoveLValRead (ctx : MoveCheckCtx) (env : MoveEnv) (lv : CppLVal) :
      Except String MoveEnv := do
    match lv with
    | .var nm =>
      requireVarLive env nm
      pure env
    | .deref p | .arrow p _ | .exprDot p _ =>
      checkMoveExpr ctx env false p
    | .index a i =>
      let env1 ← checkMoveExpr ctx env false a
      checkMoveExpr ctx env1 false i
    | .dot b _ =>
      checkMoveLValRead ctx env b

  private partial def checkMoveStmtList (ctx : MoveCheckCtx) (env : MoveEnv) (reach0 : Bool)
      (stmts : List CppStmt) : Except String (MoveCheckCtx × MoveEnv × Bool) := do
    let mut curCtx := ctx
    let mut curEnv := env
    let mut reach := reach0
    for s in stmts do
      if reach || stmtHasAnyLabelCpp s then
        let (c', e', ft) ← checkMoveStmt curCtx curEnv reach s
        curCtx := c'
        curEnv := e'
        reach := ft
      else
        match s with
        | .decl ty nm _ | .autoDecl ty nm _ | .ctorDecl ty nm _ =>
          curCtx := recordShadowCheck curCtx curEnv nm
          curCtx := { curCtx with localTys := curCtx.localTys.insert nm ty }
          curEnv := curEnv.insert nm .live
        | .structBindDecl _ _ vars _ =>
          for v in vars do
            if !v.isDiscard then
              curCtx := recordShadowCheck curCtx curEnv v.name
              curEnv := curEnv.insert v.name .live
        | _ => pure ()
    pure (curCtx, curEnv, reach)

  private partial def checkMoveScopedStmt (ctx : MoveCheckCtx) (env : MoveEnv) (reach : Bool)
      (s : CppStmt) : Except String (MoveCheckCtx × MoveEnv × Bool) := do
    let innerCtx0 : MoveCheckCtx := { ctx with scopeShadowed := {} }
    let (c', envAfter, ft) ← match s with
      | .block ss => checkMoveStmtList innerCtx0 env reach ss
      | _ => checkMoveStmt innerCtx0 env reach s
    let lbls := collectLabelsInMoveStmt {} s
    let (outCtx, outEnv) := exitCheckScope ctx env c' envAfter lbls
    pure (outCtx, outEnv, ft)

  private partial def checkMoveLoopFixpoint (ctx : MoveCheckCtx) (env0 : MoveEnv) (reach0 : Bool)
      (cond? : Option CppExpr) (step? : Option CppStmt) (body : CppStmt)
      (isDoWhile : Bool := false) :
      Except String (MoveEnv × Bool × Std.HashMap String (List MoveEnv)) := do
    let runOnce (inEnv : MoveEnv) (gotosIn : Std.HashMap String (List MoveEnv)) :
        Except String (Option MoveEnv × List MoveEnv × Option MoveEnv ×
          Std.HashMap String (List MoveEnv)) := do
      let loopCtx : MoveCheckCtx := {
        ctx with scopeShadowed := {}, breakEnvs := [], contEnvs := [], outGotoEnvs := gotosIn
      }
      if isDoWhile then
        let (c1, envB, ftB) ← checkMoveScopedStmt loopCtx inEnv reach0 body
        let preCondEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        match preCondEnvs with
        | [] => pure (none, c1.breakEnvs, none, c1.outGotoEnvs)
        | h :: tl =>
          let envPreCond := tl.foldl mergeMoveEnvs h
          let envAfterCond ← match cond? with
            | some ce => checkMoveExpr c1 envPreCond false ce
            | none => pure envPreCond
          let back? := if cond?.any isConstFalseCpp then none else some envAfterCond
          let condExit? := match cond? with
            | some ce => if isConstTrueCpp ce then none else some envAfterCond
            | none => none
          pure (condExit?, c1.breakEnvs, back?, c1.outGotoEnvs)
      else
        let envC ← match cond? with
          | some ce => if reach0 then checkMoveExpr loopCtx inEnv false ce else pure inEnv
          | none => pure inEnv
        let bodyReach := reach0 && !(cond?.any isConstFalseCpp)
        let (c1, envB, ftB) ← checkMoveScopedStmt loopCtx envC bodyReach body
        let preStepEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        let (back?, gotosOut) ← match preStepEnvs with
          | [] => pure (none, c1.outGotoEnvs)
          | h :: tl =>
            let joined := tl.foldl mergeMoveEnvs h
            match step? with
            | some stS =>
              let (cSt, envSt, _) ← checkMoveScopedStmt c1 joined true stS
              pure (some envSt, cSt.outGotoEnvs)
            | none => pure (some joined, c1.outGotoEnvs)
        let condExit? :=
          if !reach0 then none
          else match cond? with
            | some ce => if isConstTrueCpp ce then none else some envC
            | none => none
        pure (condExit?, c1.breakEnvs, back?, gotosOut)
    let (condExit1?, brkEnvs1, back1?, gotos1) ← runOnce env0 ctx.outGotoEnvs
    let (headerEnv, condExit2?, brkEnvs2, gotos2) ← match back1? with
      | none => pure (env0, condExit1?, brkEnvs1, gotos1)
      | some b1 =>
        let hdr := if reach0 then mergeMoveEnvs env0 (restrictMoveEnv env0 b1) else env0
        let (ce2?, brk2, _, g2) ← runOnce hdr ctx.outGotoEnvs
        pure (hdr, ce2?, brk2, g2)
    let exitEnvs : List MoveEnv := condExit2?.toList ++ brkEnvs2
    match exitEnvs with
    | [] => pure (restrictMoveEnv env0 headerEnv, false, gotos2)
    | h :: tl =>
      let merged := tl.foldl mergeMoveEnvs h
      pure (restrictMoveEnv env0 merged, true, gotos2)

  private partial def checkMoveStmt (ctx : MoveCheckCtx) (env : MoveEnv) (reach : Bool)
      (s : CppStmt) : Except String (MoveCheckCtx × MoveEnv × Bool) := do
    if !reach && !stmtHasAnyLabelCpp s then
      return (ctx, env, false)
    match s with
    | .empty | .usingStmt _ | .staticAssertStmt _ _ =>
      pure (ctx, env, reach)
    | .block ss =>
      checkMoveScopedStmt ctx env reach (.block ss)
    | .decl ty nm init =>
      if ty.isRValRef then
        checkClassCanMoveConstruct ctx.sym ty s!"rvalue-reference variable '{nm}'"
        let inner := ty.stripRef
        if let some cls := classNameOfQualType? ctx.sym inner then
          if inner.isConst && isMoveSensitiveClass ctx.sym cls then
            throw s!"variable '{nm}' cannot have type 'const {cls} &&' for move-only/RAII class"
      let env1 ← match init with
        | .zeroInit => pure env
        | .expr e => checkMoveExpr ctx env (!ty.isRef) e
        | .ctorArgs es =>
          let mut cur := env
          for e in es do
            let cFlag := !(e matches .call _ _ _)
            cur ← checkMoveExpr ctx cur cFlag e
          pure cur
      let ctx1 := recordShadowCheck ctx env1 nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty }
      pure (ctx', env1.insert nm .live, true)
    | .autoDecl ty nm e =>
      if ty.isRValRef then
        checkClassCanMoveConstruct ctx.sym ty s!"rvalue-reference variable '{nm}'"
        let inner := ty.stripRef
        if let some cls := classNameOfQualType? ctx.sym inner then
          if inner.isConst && isMoveSensitiveClass ctx.sym cls then
            throw s!"variable '{nm}' cannot have type 'const {cls} &&' for move-only/RAII class"
      let env1 ← checkMoveExpr ctx env (!ty.isRef) e
      let ctx1 := recordShadowCheck ctx env1 nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty }
      pure (ctx', env1.insert nm .live, true)
    | .ctorDecl ty nm args =>
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (args.map (true, ·))
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur true a
      let ctx1 := recordShadowCheck ctx cur nm
      let ctx' := { ctx1 with localTys := ctx1.localTys.insert nm ty }
      pure (ctx', cur.insert nm .live, true)
    | .structBindDecl _ _ vars e =>
      let mut cur ← checkMoveExpr ctx env true e
      let mut ctx' := ctx
      for v in vars do
        if !v.isDiscard then
          ctx' := recordShadowCheck ctx' cur v.name
          cur := cur.insert v.name .live
      pure (ctx', cur, true)
    | .assign (.var nm) none rhs =>
      let env1 ← checkMoveExpr ctx env true rhs
      pure (ctx, env1.insert nm .live, true)
    | .assign (.var nm) (some _) rhs =>
      requireVarLive env nm
      checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (.var nm) true rhs
      let env1 ← checkMoveExpr ctx env false rhs
      pure (ctx, env1, true)
    | .assign lv op? rhs =>
      checkMoveLValAssignConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        lv op?.isSome rhs
      let env1 ← checkMoveLValRead ctx env lv
      let env2 ← checkMoveExpr ctx env1 op?.isNone rhs
      pure (ctx, env2, true)
    | .incDec lv _ =>
      let env1 ← checkMoveLValRead ctx env lv
      pure (ctx, env1, true)
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ =>
      let env1 ← checkMoveExpr ctx env false e
      pure (ctx, env1, true)
    | .callStmt tgts [fn] _ args =>
      let flags :=
        callArgConsumeFlags ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys fn args
      checkMoveSeqConflict ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
        (flags.zip args)
      let mut cur := env
      for (a, cFlag) in args.zip flags do
        cur ← checkMoveExpr ctx cur cFlag a
      if let some (skipFirst, params) :=
          lookupCallTargetParams ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
            fn args then
        let checkArgs := if skipFirst then args.drop 1 else args
        checkCallByValMoveOnly ctx.sym ctx.enclosingClass? ctx.thisIsConst ctx.localTys
          params checkArgs
      let mut ctx' := ctx
      for t in tgts do
        match t with
        | .discard => pure ()
        | .decl dty nm =>
          ctx' := recordShadowCheck ctx' cur nm
          ctx' := { ctx' with localTys := ctx'.localTys.insert nm dty }
          cur := cur.insert nm .live
        | .lval (.var nm) =>
          cur := cur.insert nm .live
        | .lval lv =>
          for (a, cFlag) in args.zip flags do
            let consKeys := collectConsumedMoveKeysInExpr ctx.sym ctx.enclosingClass?
              ctx.thisIsConst ctx.localTys cFlag a
            let lhsKeys := collectLValAddrReadKeys lv
            for ck in consKeys do
              if lhsKeys.any (fun rk => moveKeyConflict rk ck) then
                throw (s!"cannot read and std::move '{prettyConflictKey ck}' in the same " ++
                  "call statement (evaluate read before move in a separate statement)")
          cur ← checkMoveLValRead ctx' cur lv
      pure (ctx', cur, true)
    | .callStmt _ _ _ args =>
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur false a
      pure (ctx, cur, true)
    | .ifStmt cond thn els? =>
      let envC ← if reach then checkMoveExpr ctx env false cond else pure env
      let (cT, envT, ftT) ← checkMoveScopedStmt ctx envC reach thn
      let (cE, envE, ftE) ←
        match els? with
        | some els => checkMoveScopedStmt cT envC reach els
        | none => pure (cT, envC, reach)
      let res :=
        match ftT, ftE with
        | true, true => (cE, mergeMoveEnvs envT envE, true)
        | true, false => (cE, envT, true)
        | false, true => (cE, envE, true)
        | false, false => (cE, envC, false)
      pure res
    | .whileStmt cond body =>
      let (envOut, ft, gotosOut) ← checkMoveLoopFixpoint ctx env reach (some cond) none body false
      pure ({ ctx with outGotoEnvs := gotosOut }, envOut, ft)
    | .doWhileStmt body cond =>
      let (envOut, ft, gotosOut) ← checkMoveLoopFixpoint ctx env reach (some cond) none body true
      pure ({ ctx with outGotoEnvs := gotosOut }, envOut, ft)
    | .forStmt init? cond? step? body =>
      let innerCtx0 : MoveCheckCtx := { ctx with scopeShadowed := {} }
      let (forCtx, envInit, ftI) ← match init? with
        | some (.block ss) => checkMoveStmtList innerCtx0 env reach ss
        | some i => checkMoveStmt innerCtx0 env reach i
        | none => pure (innerCtx0, env, reach)
      let (envLoopOut, ft, gotosOut) ←
        checkMoveLoopFixpoint forCtx envInit ftI cond? step? body false
      let lbls := collectLabelsInMoveStmt {} (.forStmt init? cond? step? body)
      let snap := forCtx.scopeShadowed
      let goto' := restoreShadowedGotoMap ctx.outGotoEnvs gotosOut lbls snap
      let outEnv := restrictMoveEnv env envLoopOut snap
      pure ({ ctx with outGotoEnvs := goto' }, outEnv, ft)
    | .switchStmt scrut arms =>
      let envS ← if reach then checkMoveExpr ctx env false scrut else pure env
      let mut brkExits : List MoveEnv := []
      let mut fallEnv? : Option MoveEnv := none
      let mut outConts := ctx.contEnvs
      let mut outGotos := ctx.outGotoEnvs
      for arm in arms do
        let hasDirect := reach && (!arm.vals.isEmpty || arm.hasDefault)
        let (armEnv, armReach) := match hasDirect, fallEnv? with
          | true, some fe => (mergeMoveEnvs envS fe, true)
          | true, none => (envS, true)
          | false, some fe => (fe, true)
          | false, none => (envS, false)
        let armCtx : MoveCheckCtx := {
          ctx with
          scopeShadowed := {}, breakEnvs := [], contEnvs := outConts, outGotoEnvs := outGotos
        }
        let (cA, envA, ftA) ← checkMoveStmtList armCtx armEnv armReach arm.body
        let armLbls := arm.body.foldl collectLabelsInMoveStmt {}
        let snap := cA.scopeShadowed
        outConts := restoreNewExitEnvs outConts.length cA.contEnvs snap
        outGotos := restoreShadowedGotoMap outGotos cA.outGotoEnvs armLbls snap
        brkExits := brkExits ++ (cA.breakEnvs.map fun e => restoreShadowedEnv e snap)
        fallEnv? := if ftA then some (restrictMoveEnv envS envA snap) else none
      let exitEnvs : List MoveEnv :=
        (if reach && !(arms.any (·.hasDefault)) then [envS] else []) ++
        brkExits ++ fallEnv?.toList
      let outCtx := { ctx with contEnvs := outConts, outGotoEnvs := outGotos }
      match exitEnvs with
      | [] => pure (outCtx, envS, false)
      | h :: tl => pure (outCtx, restrictMoveEnv env (tl.foldl mergeMoveEnvs h), true)
    | .breakStmt =>
      pure ({ ctx with breakEnvs := env :: ctx.breakEnvs }, env, false)
    | .continueStmt =>
      pure ({ ctx with contEnvs := env :: ctx.contEnvs }, env, false)
    | .retStmt vals =>
      let mut cur := env
      match ctx.retTy.ty with
      | .tuple ts =>
        for (v, t) in vals.zip ts do
          cur ← checkMoveExpr ctx cur (!t.isRef) v
      | _ =>
        let cFlag := !ctx.retTy.isRef
        for v in vals do cur ← checkMoveExpr ctx cur cFlag v
      pure (ctx, cur, false)
    | .gotoStmt lbl =>
      pure ({ ctx with outGotoEnvs := pushGotoLabelEnv ctx.outGotoEnvs lbl env }, env, false)
    | .labelStmt lbl inner =>
      let incoming : List MoveEnv :=
        (if reach then [env] else []) ++ (ctx.inLabelEnvs.get? lbl).toList
      match incoming with
      | [] => checkMoveStmt ctx env false inner
      | h :: tl =>
        let lblEnv := restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
        checkMoveStmt ctx lblEnv true inner
    | other =>
      throw s!"unexpected unlowered statement in checkMoveUseAfterMove: {repr other}"
end

private def runMoveStmtListFixpoint (mctx : MoveCheckCtx) (initEnv : MoveEnv)
    (body : List CppStmt) : Except String Unit := do
  if !(body.any stmtHasAnyGotoInMove) then
    let _ ← checkMoveStmtList mctx initEnv true body
    return ()
  let nLbls := body.foldl (fun n s => n + countLabelsInMoveStmt s) 0
  let maxRounds := nLbls * 6 + 4
  let mut curLblEnvs : Std.HashMap String MoveEnv := {}
  for _ in [:maxRounds] do
    let (cOut, _, _) ← checkMoveStmtList { mctx with inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
      initEnv true body
    let nextLblEnvs := collapseGotoLabelEnvs curLblEnvs cOut.outGotoEnvs
    if labelEnvMapEq curLblEnvs nextLblEnvs then
      return ()
    curLblEnvs := nextLblEnvs
  let _ ← checkMoveStmtList { mctx with inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
    initEnv true body
  pure ()

/-- Run static linear use-after-move verification on a single body with `params`. -/
def checkMoveBody (sym : SymbolTable) (params : List ParamDecl) (body : List CppStmt)
    (enclosingClass? : Option String := none) (retTy : QualType := QualType.plain .void)
    (thisIsConst : Bool := false) : Except String Unit := do
  let mut initEnv : MoveEnv := {}
  let mut initTys : Std.HashMap String QualType := {}
  for p in params do
    if let some nm := p.name then
      initEnv := initEnv.insert nm .live
      initTys := initTys.insert nm p.ty
  runMoveStmtListFixpoint { sym, enclosingClass?, thisIsConst, retTy, localTys := initTys }
    initEnv body

/-- Run `checkMoveUseAfterMove` across every function, method, constructor, and destructor
in `unit`, rejecting use-after-move at compile time. -/
def checkMoveUseAfterMove (sym : SymbolTable) (unit : CppUnit) : Except String Unit := do
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      checkFnSigMoveRules sym fd.name fd.retTy fd.params false
      if let some body := fd.body then
        checkMoveBody sym fd.params body none fd.retTy false
    | .classDecl cd =>
      if !cd.isForwardDecl then
        let ci? := sym.classes.get? cd.name
        for m in cd.methods do
          checkFnSigMoveRules sym s!"{cd.name}::{m.name}" m.retTy m.params false
          if let some body := m.body then
            let enc? := if m.isStatic then none else some cd.name
            let thisC := !m.isStatic && m.isConst
            checkMoveBody sym m.params body enc? m.retTy thisC
        for c in cd.ctors do
          if !c.isDeleted then
            checkFnSigMoveRules sym s!"{cd.name}::{cd.name}" (QualType.plain .void) c.params
              (isMoveCtorSig sym cd.name c.params)
            if let some body := c.body then
              let mut env0 : MoveEnv := {}
              let mut tys0 : Std.HashMap String QualType := {}
              for p in c.params do
                if let some nm := p.name then
                  env0 := env0.insert nm .live
                  tys0 := tys0.insert nm p.ty
              let mctx : MoveCheckCtx := {
                sym, enclosingClass? := some cd.name, thisIsConst := false
                retTy := QualType.plain .void, localTys := tys0
              }
              -- Check member initializers in strict member declaration order (`ci.fields`)
              let orderedInits : List MemberInit := match ci? with
                | some ci =>
                  let byDecl := ci.fields.filterMap fun fi =>
                    c.inits.find? (·.fieldName == fi.name)
                  let extras := c.inits.filter fun mi =>
                    !(ci.fields.any (·.name == mi.fieldName))
                  byDecl ++ extras
                | none => c.inits
              for mi in orderedInits do
                for a in mi.args do
                  let cFlag := !(a matches .call _ _ _)
                  env0 ← checkMoveExpr mctx env0 cFlag a
              runMoveStmtListFixpoint mctx env0 body
        if let some dt := cd.dtor then
          if let some body := dt.body then
            checkMoveBody sym [] body (some cd.name) (QualType.plain .void) false
    | _ => pure ()

/-! ## 4. Typechecking `AssignOpDecl` Bodies & Pre-RAII Move Lowering (`checkAndLowerMoves`) -/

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
                  checkMoveBody sym [aop.param] checkedBody (some ci.canonName)
                    (QualType.plain .void) false
                  spec := {
                    spec with moveAssignDecl := some { aop with body := some checkedBody }
                  }
            specs := specs.insert cd.name spec
  pure { mt with specs, fieldDefaults := fieldDefs }

/-- Emit a regular (non-move) subobject constructor call `subCtorMangled(cargs')` targeting
`(dstExpr, dstLv, dstIsMem)` of class `subCls`. -/
private def emitSubobjCtorInit (subCls : String) (subCi : ClassInfo)
    (dstExpr : CppExpr) (dstLv : CppLVal) (dstIsMem : Bool)
    (subCtorMangled : String) (cargs' : List CppExpr) : MoveLowerM (List CppStmt) := do
  let st ← get
  if dstIsMem then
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

/-- Emit polymorphic `__vtag` assignment for derived class `ci` after `__base` initialization. -/
private def emitDerivedVtagStmt (sym : SymbolTable) (ci : ClassInfo) (dstExpr : CppExpr)
    (dstIsMem : Bool) : List CppStmt :=
  if !ci.isPolymorphic || !dstIsMem then []
  else match ci.vtag, ci.polyRoot with
    | some vt, some root =>
      let depth := (baseChainDepth sym ci.canonName root).getD 1
      let rec mkVtagLv (d : Nat) : CppLVal :=
        match dstExpr with
        | .thisExpr =>
          if d == 0 then .arrow .thisExpr "__vtag"
          else
            let b0 := CppLVal.arrow .thisExpr "__base"
            let bk := (List.range (d - 1)).foldl (fun acc _ => .dot acc "__base") b0
            .dot bk "__vtag"
        | _ =>
          match exprToMoveLVal? dstExpr with
          | some baseLv =>
            let bk := (List.range d).foldl (fun acc _ => .dot acc "__base") baseLv
            .dot bk "__vtag"
          | none => .arrow .thisExpr "__vtag"
      [.assign (mkVtagLv depth) none (.intLit (Int.ofNat vt) .u true)]
    | _, _ => []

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
        let markDead? := if (stNow.localTys.get? sNm).any (·.isAnyRef) then none else some sNm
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
                  if substCfg?.isSome || srcIsRef then none else some srcNm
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
      let stmts ← emitMoveConstructGen plainTy clsCanon (.var tmp) (.var tmp) dstIsMem
        (.var srcNm) (.var srcNm) (some tmp) (if srcIsRef then none else some srcNm) fuel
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
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn [arg]
      let arg' ← lowerMoveExpr (flags.headD false) fuel arg
      pure (.call [fn] isG [arg'])
    | .call [fn] isG args =>
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn args
      let mut args' : List CppExpr := []
      for (a, cFlag) in args.zip flags do
        args' := args' ++ [← lowerMoveExpr cFlag fuel a]
      pure (.call [fn] isG args')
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
    | .sizeofExpr s => pure (.sizeofExpr (← lowerMoveExpr false fuel s))
    | .offsetof t fld => pure (.offsetof (stripRValRefType t) fld)
    | .unary op s => pure (.unary op (← lowerMoveExpr false fuel s))
    | .binary .logand l r =>
      let l' ← lowerMoveExpr false fuel l
      let (rPre, rTemps, r') ← withIsolatedMovePre (lowerMoveExpr false fuel r)
      if rPre.isEmpty && rTemps.isEmpty then pure (.binary .logand l' r')
      else
        let sc ← freshMoveTmp "sc"
        emitMovePre (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitMovePre (.ifStmt l' (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary .logor l r =>
      let l' ← lowerMoveExpr false fuel l
      let (rPre, rTemps, r') ← withIsolatedMovePre (lowerMoveExpr false fuel r)
      if rPre.isEmpty && rTemps.isEmpty then pure (.binary .logor l' r')
      else
        let sc ← freshMoveTmp "sc"
        emitMovePre (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitMovePre (.ifStmt (.unary .lognot l')
          (.block (rPre ++ [.assign (.var sc) none r'])) none)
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
        let markSrcDead? := if srcIsRef then none else some srcNm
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

  private partial def lowerMoveStmt (fuel : Nat) (s : CppStmt) : MoveLowerM (List CppStmt) := do
    let st ← get
    match s with
    | .empty => pure [.empty]
    | .block ss => pure [.block (← lowerMoveStmtList fuel ss)]
    | .decl rawTy nm init =>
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
                let markDead? := if srcIsRef then none else some srcNm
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
                let stage1 ← emitMoveIntoTarget shad isMemOnly
                let stage2 : List CppStmt :=
                  if isMemOnly then
                    [.decl ty nm .zeroInit] ++
                      emitMemberwiseTransfer st.sym (.var nm) (.var shad) clsCanon ++
                      [mkMarkDead shad]
                  else
                    [.decl ty nm (.expr (.var shad)), mkMarkDead shad]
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
        if let some clsCanon := classNameOfQualType? st.sym lty.stripRef then
          if let some ci := st.sym.classes.get? clsCanon then
            let isCopyLVal :=
              !ci.isMoveOnly && !ci.hasDeletedCopyAssign && !ci.needsDtor &&
              isSyntacticLValIn st.sym st.enclosingClass? st.thisIsConst st.localTys rhs
            if !isCopyLVal &&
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
    | .assign lv none rhs =>
      let lv' ← lowerMoveLVal fuel lv
      let stPre ← get
      if let some lvTy := inferMoveLValTy stPre lv' then
        let valTy := { lvTy.stripRef with isConst := false }
        if let some clsCanon := classNameOfQualType? stPre.sym valTy then
          if let some ci := stPre.sym.classes.get? clsCanon then
            let isCopyLVal :=
              !ci.isMoveOnly && !ci.hasDeletedCopyAssign && !ci.needsDtor &&
              isSyntacticLValIn stPre.sym stPre.enclosingClass? stPre.thisIsConst stPre.localTys rhs
            if !isCopyLVal &&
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
      let flags :=
        callArgConsumeFlags st.sym st.enclosingClass? st.thisIsConst st.localTys fn [arg]
      let arg' ← lowerMoveExpr (flags.headD false) fuel arg
      pure [.callStmt [] [fn] isG [arg']]
    | .callStmt tgts [fn] isG args =>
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
          let dty' := stripRValRefType dty
          registerMoveLocal nm dty'
          tgts' := tgts' ++ [.decl dty' nm]
        | .lval lv =>
          tgts' := tgts' ++ [.lval (← lowerMoveLVal fuel lv)]
      pure [.callStmt tgts' [fn] isG args']
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM (lowerMoveExpr false fuel)
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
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
              let markSrcDead? := if lty.isRef then none else some srcNm
              let stmts ← emitMoveConstructGen valTy clsCanon (.var tmp) (.var tmp) dstIsMem
                (.var srcNm) (.var srcNm) (some tmp) markSrcDead? fuel
              return stmts ++ [mkMarkDead tmp, .retStmt [.var tmp]]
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
    (thisIsConst : Bool := false) :
    Except String (List ParamDecl × Option (List CppStmt) × List MemberInit) := do
  let mut newParams : List ParamDecl := []
  let mut initLocs : Std.HashMap String QualType := {}
  let mut prolog : List CppStmt := []
  let mut ownedRaiiParams : Std.HashSet String := {}
  for (idx, p) in (List.range params.length).zip params do
    let valTy := stripRValRefType p.ty
    let needsOwnedDtor : Bool :=
      if valTy.isAnyRef then false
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
        newParams := newParams ++ [{ p with ty := valTy, name := some inNm }]
        prolog := prolog ++ [.decl valTy pNm (.expr (.var inNm))]
      else
        newParams := newParams ++ [{ p with ty := valTy }]
    | _, _ =>
      newParams := newParams ++ [{ p with ty := valTy }]
  match body? with
  | none =>
    let origInits := (ctorInitInfo?.map (·.2.2)).getD []
    pure (newParams, none, origInits)
  | some body =>
    let addrTaken := collectAddrTakenInStmts sym body
    let st0 : MoveLowerState := {
      sym, mt, enclosingClass?, thisIsConst, retTy
      localTys := initLocs, addrTakenLocals := addrTaken
    }
    let ((initStmts, remInits, body'), _) ← (do
      let (iSs, rem) ← match ctorInitInfo? with
        | some (cd, ci, inits) =>
          let needsLower := inits.any fun mi =>
            mi.args.any (exprNeedsCtorInitLowering sym ownedRaiiParams)
          if needsLower then lowerCtorInitsInDeclOrder cd ci inits
          else pure ([], inits)
        | none => pure ([], [])
      let b' ← lowerMoveStmtList 16 body
      pure (iSs, rem, b')).run st0
    pure (newParams, some (prolog ++ initStmts ++ body'), remInits)

/-- Pre-RAII move lowering entry point: checks use-after-move across all bodies, checks user
`operator=(T &&)` bodies, expands move constructions / move assignments / `std::move` transfers,
and strips all `.rvalRef` types into pure value/SROA ownership. -/
def checkAndLowerMoves (hooks : ResolveHooks) (sym0 : SymbolTable) (mt0 : MoveTable)
    (unit0 : CppUnit) : Except String (CppUnit × SymbolTable) := do
  checkMoveUseAfterMove sym0 unit0
  let mt ← checkMoveAssignBodies hooks sym0 unit0 mt0
  let mut sym := sym0
  let mut outDecls : List CppDecl := []
  for d in unit0.decls do
    match d with
    | .fnDecl fd =>
      let (ps', body'?, _) ←
        prepareOwnedParamsAndBody sym0 mt fd.params fd.body none fd.retTy none false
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
          sym := {
            sym with
            classes := sym.classes.insert cd.name
              { ci with ctors := filteredCtorInfos, methods := updMethMap }
          }
        outDecls := outDecls ++ [.classDecl {
          cd with ctors := keptCtors, methods := meths', dtor := dtor', assignOps := []
        }]
    | other =>
      outDecls := outDecls ++ [other]
  -- Strip `.rvalRef` across all `fnByMangled` entries (including `__val`/`__sroa`/`__mem` helpers)
  let strippedByMangled := sym.fnByMangled.toList.foldl (fun m (k, fi) =>
    m.insert k {
      fi with
      retTy := stripRValRefType fi.retTy
      params := fi.params.map fun p => { p with ty := stripRValRefType p.ty }
    }) ({} : Std.HashMap String FnInfo)
  pure ({ decls := outDecls }, { sym with fnByMangled := strippedByMangled })

/-! ## 5. Post-RAII Destructor Suppression & Conditional Guarding (`pruneMovedDtors`) -/

/-- Post-RAII pass: suppresses RAII destructor calls on statically moved-from locals (`0` overhead)
and guards destructor calls on conditionally moved-from locals (`if (__cpp_alive_x)`). -/
def pruneMovedDtors (sym : SymbolTable) (unit : CppUnit) : CppUnit :=
  let decls' := unit.decls.map fun
    | .fnDecl fd =>
      .fnDecl { fd with body := fd.body.map (pruneBodyDtors sym fd.params) }
    | .classDecl cd =>
      if cd.isForwardDecl then .classDecl cd
      else
        let meths' := cd.methods.map fun m =>
          { m with body := m.body.map (pruneBodyDtors sym m.params) }
        let ctors' := cd.ctors.map fun c =>
          { c with body := c.body.map (pruneBodyDtors sym c.params) }
        let dtor' := cd.dtor.map fun dt =>
          { dt with body := dt.body.map (pruneBodyDtors sym []) }
        .classDecl { cd with methods := meths', ctors := ctors', dtor := dtor' }
    | other => other
  { decls := decls' }

end LeanQbe.T.Frontend.C0.Cpp
