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
  moved-from variable (unless reassigned first), including 2-pass loop back-edge checking.
* `lowerMovesPreRaii` + `pruneMovedDtors`: lowers `T &&`, move constructors, and move assignment
  to pure Extended C0 (zero IR changes!), suppressing RAII destructors on statically moved-from
  locals and guarding destructors on conditionally moved-from locals.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## 1. Move-Constructor & Move-Assignment Signature Classification -/

/-- True iff `params` has move-constructor signature `C(C &&)` (non-const rvalue ref to `cls`). -/
def isMoveCtorSig (sym : SymbolTable) (clsCanon : String) (params : List ParamDecl) : Bool :=
  match params with
  | [p] =>
    match p.ty.ty with
    | .rvalRef inner => !inner.isConst && classNameOfQualType? sym inner == some clsCanon
    | _ => false
  | _ => false

/-- True iff `p` is a copy-assignment parameter `const C &`, `C &`, or `C`. -/
def isCopyAssignParam (sym : SymbolTable) (clsCanon : String) (p : ParamDecl) : Bool :=
  !p.ty.isRValRef && classNameOfQualType? sym p.ty.stripRef == some clsCanon

/-- True iff `p` is a move-assignment parameter `C &&` (non-const rvalue ref to `cls`). -/
def isMoveAssignParam (sym : SymbolTable) (clsCanon : String) (p : ParamDecl) : Bool :=
  match p.ty.ty with
  | .rvalRef inner => !inner.isConst && classNameOfQualType? sym inner == some clsCanon
  | _ => false

/-- Stored move constructor and move assignment implementation for a move-enabled class. -/
structure ClassMoveSpec : Type where
  clsCanon : String
  moveCtorMangled : Option String := none
  moveCtorDecl : Option CtorDecl := none
  moveAssignDecl : Option AssignOpDecl := none
  isDefaultMoveCtor : Bool := true
  isDefaultMoveAssign : Bool := true
  deriving Inhabited

/-- Per-TU table of move-enabled classes. -/
structure MoveTable : Type where
  specs : Std.HashMap String ClassMoveSpec := {}
  deriving Inhabited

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

  let mut outDecls : List CppDecl := []
  let mut classList : List ClassDecl := []
  for d in unit0.decls do
    match d with
    | .classDecl cd =>
      if cd.isForwardDecl then outDecls := outDecls ++ [d]
      else
        let cd' := clsMap.getD cd.name cd
        classList := classList ++ [cd']
        outDecls := outDecls ++ [.classDecl cd']
    | .outOfLineAssignOp _ _ => pure ()
    | other => outDecls := outDecls ++ [other]

  -- Fixpoint over subobject fields to propagate `isMoveOnly` / `hasMoveCtor`
  let mut sym := sym0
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
        match classNameOfQualType? sym f.ty with
        | some sub => (sym.classes.get? sub).any (·.isMoveOnly)
        | none => false
      let anyFieldHasMove := ci.fields.any fun f =>
        match classNameOfQualType? sym f.ty with
        | some sub => (sym.classes.get? sub).any (·.hasMoveCtor)
        | none => false
      let allFieldsCanMove := ci.fields.all fun f =>
        match classNameOfQualType? sym f.ty with
        | some sub => (sym.classes.get? sub).all fun sci => !sci.isMoveOnly || sci.hasMoveCtor
        | none => !(f.ty.ty matches .array _ _)

      let hasMoveCtor : Bool :=
        match expMoveCtor? with
        | some mc => !mc.isDeleted
        | none =>
          !ci.hasUserDtor && allFieldsCanMove && (anyFieldMoveOnly || anyFieldHasMove)

      let hasMoveAssign : Bool :=
        match expMoveAssign? with
        | some ma => !ma.isDeleted
        | none =>
          !ci.hasUserDtor && expMoveCtor?.isNone && allFieldsCanMove &&
          (anyFieldMoveOnly || anyFieldHasMove)

      let delCopyCtor : Bool :=
        (expCopyCtor?.any (·.isDeleted)) ||
        (expCopyCtor?.isNone &&
          (expMoveCtor?.isSome || expMoveAssign?.isSome || anyFieldMoveOnly || ci.needsDtor))
      let delCopyAssign : Bool :=
        (expCopyAssign?.any (·.isDeleted)) ||
        (expCopyAssign?.isNone &&
          (expMoveCtor?.isSome || expMoveAssign?.isSome || anyFieldMoveOnly || ci.needsDtor))
      let isMoveOnly := delCopyCtor || delCopyAssign

      if hasMoveCtor != ci.hasMoveCtor || hasMoveAssign != ci.hasMoveAssign ||
         isMoveOnly != ci.isMoveOnly || delCopyAssign != ci.hasDeletedCopyAssign then
        changed := true
        let ci' := {
          ci with
          hasMoveCtor, hasMoveAssign, isMoveOnly, hasDeletedCopyAssign := delCopyAssign
        }
        sym := { sym with classes := sym.classes.insert cd.name ci' }
    if !changed then break

  let mut specs : Std.HashMap String ClassMoveSpec := {}
  for cd in classList do
    let some ci := sym.classes.get? cd.name | continue
    if ci.hasMoveCtor || ci.hasMoveAssign then
      let expMc? := cd.ctors.find? fun c => isMoveCtorSig sym cd.name c.params && !c.isDeleted
      let mcInfo? := ci.ctors.find? fun c => isMoveCtorSig sym cd.name c.params && !c.isDeleted
      let expMa? := cd.assignOps.find? fun a =>
        isMoveAssignParam sym cd.name a.param && !a.isDeleted
      specs := specs.insert cd.name {
        clsCanon := cd.name
        moveCtorMangled := mcInfo?.map (·.mangledName)
        moveCtorDecl := expMc?
        moveAssignDecl := expMa?
        isDefaultMoveCtor := expMc?.all (·.isDefaulted)
        isDefaultMoveAssign := expMa?.all (·.isDefaulted)
      }
  pure ({ decls := outDecls }, sym, { specs })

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
    if ci.isMoveOnly && src.ty.stripRef.isConst then
      throw s!"{ctxDesc}: cannot move from const '{ppQualType src.ty}'"
    if ci.isMoveOnly && !ci.hasMoveCtor then
      throw s!"{ctxDesc}: class '{clsCanon}' has deleted copy and no move constructor"

/-- Pass-3 `ResolveHooks` for `std::move`, move-only variable initializations, move assignments,
and return-by-move (`return std::move(p);` and NRVO `return p;`). -/
def moveHooks : ResolveHooks := {
  resolveSpecialExpr := fun ctx chk e => do
    match e with
    | .stdMove innerRaw =>
      let ti ← chk ctx innerRaw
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
    | .autoDecl declTy nm initRaw =>
      let ti ← chk ctx initRaw
      if !declTy.isAnyRef then
        let base := ti.ty.stripRef
        if let some clsCanon := classNameOfQualType? ctx.sym base then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor then
              let deduced : QualType := { ty := base.ty, isConst := declTy.isConst }
              checkMoveOrCopyInit ctx.sym deduced ti s!"initialization of '{nm}'"
              let isMem := ci.kind == .memOnly
              let lv : LocalVarInfo := {
                name := nm, ty := deduced, isLVal := true, isMemBacked := isMem
              }
              return some (.decl deduced nm (.expr ti.expr), [lv])
      pure none
    | .decl rawTy nm (.expr initRaw) =>
      let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings rawTy
      if !rty.isAnyRef then
        if let some clsCanon := classNameOfQualType? ctx.sym rty then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor then
              let ti ← chk ctx initRaw
              checkMoveOrCopyInit ctx.sym rty ti s!"initialization of '{nm}'"
              let isMem := ci.kind == .memOnly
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
                let lv : LocalVarInfo := {
                  name := nm, ty := rty, isLVal := true, isMemBacked := false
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
              if loc.ty.isConst || (loc.ty.isRef && lvBase.isConst) then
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
                if ci.isMoveOnly && tr.ty.stripRef.isConst then
                  throw s!"cannot move-assign from const '{ppQualType tr.ty}'"
                if ci.isMoveOnly && !ci.hasMoveAssign then
                  throw s!"move assignment is deleted or unavailable for '{clsCanon}'"
              return some (.assign (.var nm) none tr.expr, [])
      pure none
    | .assign (.dot (.var baseNm) fld) op? rhsRaw =>
      if let some loc := ctx.lookupLocal baseNm then
        if !loc.ty.isConst && !(loc.ty.isRef && loc.ty.stripRef.isConst) then
          if let some ownerCls := classNameOfQualType? ctx.sym loc.ty.stripRef then
            if let some ownerCi := ctx.sym.classes.get? ownerCls then
              if let some fi := ownerCi.fields.find? (·.name == fld) then
                if let some subCls := classNameOfQualType? ctx.sym fi.ty then
                  if let some subCi := ctx.sym.classes.get? subCls then
                    if subCi.isMoveOnly || subCi.hasMoveAssign || subCi.hasDeletedCopyAssign then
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
                        if subCi.isMoveOnly && !subCi.hasMoveAssign then
                          throw s!"move assignment is deleted or unavailable for '{subCls}'"
                      return some (.assign (.dot (.var baseNm) fld) none tr.expr, [])
      pure none
    | .retStmt [vRaw] =>
      if !ctx.retTy.isAnyRef then
        if let some clsCanon := classNameOfQualType? ctx.sym ctx.retTy then
          if let some ci := ctx.sym.classes.get? clsCanon then
            if ci.isMoveOnly || ci.hasMoveCtor then
              let tv ← chk ctx vRaw
              if !canonTypeEq ctx.sym ctx.retTy.ty tv.ty.stripRef.ty then
                throw (s!"return value: expected '{ppQualType ctx.retTy}', " ++
                  s!"got '{ppQualType tv.ty}'")
              -- Implicit NRVO move on `return local_var;` of a non-const value/rvalRef local!
              if tv.isLVal then
                match tv.expr with
                | .var nm =>
                  match ctx.lookupLocal nm with
                  | some loc =>
                    if !loc.ty.isRef && !loc.ty.isConst then
                      return some (.retStmt [.stdMove (.var nm)], [])
                  | none => pure ()
                | _ => pure ()
                if ci.isMoveOnly then
                  throw (s!"cannot return lvalue of move-only type '{ppQualType ctx.retTy}' " ++
                    "by copy (use std::move on an owned local variable)")
              else
                if ci.isMoveOnly && tv.ty.stripRef.isConst then
                  throw s!"cannot move-return const '{ppQualType tv.ty}'"
              return some (.retStmt [tv.expr], [])
      pure none
    | _ => pure none
}

/-! ## 3. Static Linear Ownership & Use-After-Move Dataflow Checker (`checkMoveUseAfterMove`) -/

/-- Abstract ownership state of a local variable along control-flow paths. -/
inductive MoveState : Type
  | live
  | moved
  | maybeMoved
  deriving BEq, Repr, Inhabited

/-- Lattice join of `MoveState` at control-flow merge points. -/
def MoveState.join : MoveState → MoveState → MoveState
  | .live, .live => .live
  | .moved, .moved => .moved
  | _, _ => .maybeMoved

private abbrev MoveEnv := Std.HashMap String MoveState

private def mergeMoveEnvs (a b : MoveEnv) : MoveEnv := Id.run do
  let mut out : MoveEnv := a
  for (k, vb) in b.toList do
    match out.get? k with
    | some va => out := out.insert k (va.join vb)
    | none => out := out.insert k vb
  return out

private def restrictMoveEnv (dom : MoveEnv) (cur : MoveEnv) : MoveEnv := Id.run do
  let mut out : MoveEnv := {}
  for (k, v0) in dom.toList do
    out := out.insert k (cur.getD k v0)
  return out

private def moveEnvEq (a b : MoveEnv) : Bool :=
  a.size == b.size && a.toList.all fun (k, v) => b.get? k == some v

private def labelEnvMapEq (a b : Std.HashMap String MoveEnv) : Bool :=
  a.size == b.size && a.toList.all fun (k, va) =>
    match b.get? k with
    | some vb => moveEnvEq va vb
    | none => false

private def pushGotoLabelEnv (m : Std.HashMap String (List MoveEnv)) (lbl : String)
    (env : MoveEnv) : Std.HashMap String (List MoveEnv) :=
  m.insert lbl (env :: m.getD lbl [])

private def collapseGotoLabelEnvs (prev : Std.HashMap String MoveEnv)
    (gotos : Std.HashMap String (List MoveEnv)) : Std.HashMap String MoveEnv := Id.run do
  let mut out := prev
  for (lbl, envs) in gotos.toList do
    match envs with
    | [] => pure ()
    | h :: tl =>
      let merged := tl.foldl mergeMoveEnvs h
      let next := match out.get? lbl with
        | some old => mergeMoveEnvs old merged
        | none => merged
      out := out.insert lbl next
  return out

private partial def stmtHasAnyLabelCpp : CppStmt → Bool
  | .labelStmt _ _ => true
  | .block ss => ss.any stmtHasAnyLabelCpp
  | .ifStmt _ t e? => stmtHasAnyLabelCpp t || (e?.any stmtHasAnyLabelCpp)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasAnyLabelCpp b
  | .forStmt i? _ _ b => (i?.any stmtHasAnyLabelCpp) || stmtHasAnyLabelCpp b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasAnyLabelCpp
  | _ => false

private partial def stmtHasAnyGotoInMove : CppStmt → Bool
  | .gotoStmt _ => true
  | .block ss => ss.any stmtHasAnyGotoInMove
  | .ifStmt _ t e? => stmtHasAnyGotoInMove t || (e?.any stmtHasAnyGotoInMove)
  | .whileStmt _ b | .doWhileStmt b _ => stmtHasAnyGotoInMove b
  | .forStmt i? _ st? b =>
    (i?.any stmtHasAnyGotoInMove) || (st?.any stmtHasAnyGotoInMove) || stmtHasAnyGotoInMove b
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasAnyGotoInMove
  | .labelStmt _ inner => stmtHasAnyGotoInMove inner
  | _ => false

private partial def countLabelsInMoveStmt : CppStmt → Nat
  | .labelStmt _ inner => 1 + countLabelsInMoveStmt inner
  | .block ss => ss.foldl (fun n s => n + countLabelsInMoveStmt s) 0
  | .ifStmt _ t e? =>
    countLabelsInMoveStmt t + (e?.map countLabelsInMoveStmt |>.getD 0)
  | .whileStmt _ b | .doWhileStmt b _ => countLabelsInMoveStmt b
  | .forStmt i? _ _ b =>
    (i?.map countLabelsInMoveStmt |>.getD 0) + countLabelsInMoveStmt b
  | .switchStmt _ arms =>
    arms.foldl (fun n a => n + a.body.foldl (fun m s => m + countLabelsInMoveStmt s) 0) 0
  | _ => 0

private def prettyMovedVarName (nm : String) : String :=
  if nm.endsWith "__iv_sz" then (nm.dropEnd 7).toString else nm

private structure MoveCheckCtx where
  sym : SymbolTable
  localTys : Std.HashMap String QualType := {}
  breakEnvs : List MoveEnv := []
  contEnvs : List MoveEnv := []
  inLabelEnvs : Std.HashMap String MoveEnv := {}
  outGotoEnvs : Std.HashMap String (List MoveEnv) := {}

private def requireVarLive (env : MoveEnv) (nm : String) : Except String Unit :=
  match env.get? nm with
  | some .moved =>
    let pnm := prettyMovedVarName nm
    throw s!"use of moved-from variable '{pnm}' (use-after-move is forbidden unless reassigned)"
  | some .maybeMoved =>
    let pnm := prettyMovedVarName nm
    throw s!"use of potentially moved-from variable '{pnm}' (moved on a conditional path)"
  | _ => pure ()

private def isSyntacticLVal (sym : SymbolTable) : CppExpr → Bool
  | .var _ | .field _ _ | .arrow _ _ | .index _ _ | .unary .deref _ => true
  | .call [fn] _ _ =>
    match sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => false
  | _ => false

private def checkCallByValMoveOnly (sym : SymbolTable) (params : List ParamDecl)
    (args : List CppExpr) : Except String Unit := do
  for (p, a) in params.zip args do
    if !p.ty.isAnyRef then
      if let some cls := classNameOfQualType? sym p.ty then
        if let some ci := sym.classes.get? cls then
          if ci.isMoveOnly && isSyntacticLVal sym a then
            throw (s!"cannot copy lvalue argument into move-only parameter of type " ++
              s!"'{ppQualType p.ty}' (copy constructor is deleted; use std::move(...))")

mutual
  private partial def checkMoveExpr (ctx : MoveCheckCtx) (env : MoveEnv) (e : CppExpr) :
      Except String MoveEnv := do
    match e with
    | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr
    | .thisExpr | .qualVar _ _ | .sizeofTy _ | .alignofTy _ | .offsetof _ _ =>
      pure env
    | .var nm =>
      requireVarLive env nm
      pure env
    | .stdMove (.var nm) =>
      requireVarLive env nm
      if let some lty := ctx.localTys.get? nm then
        if lty.isConst || (lty.isRef && lty.stripRef.isConst) then
          throw s!"cannot std::move from const variable '{prettyMovedVarName nm}'"
      pure (env.insert nm .moved)
    | .stdMove sub =>
      checkMoveExpr ctx env sub
    | .stdCall "__cpp_ivec_moved" [] [.var nm] =>
      pure (env.insert nm .moved)
    | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
    | .unary _ s | .field s _ | .arrow s _ | .optSome _ s | .expErr _ _ s =>
      checkMoveExpr ctx env s
    | .expOk _ _ (some s) => checkMoveExpr ctx env s
    | .expOk _ _ none | .optNone _ => pure env
    | .binary .logand l r | .binary .logor l r =>
      let envL ← checkMoveExpr ctx env l
      let envR ← checkMoveExpr ctx envL r
      pure (mergeMoveEnvs envL envR)
    | .binary _ l r | .index l r | .spanMake _ l r =>
      let env1 ← checkMoveExpr ctx env l
      checkMoveExpr ctx env1 r
    | .ternary c t f =>
      let envC ← checkMoveExpr ctx env c
      let envT ← checkMoveExpr ctx envC t
      let envF ← checkMoveExpr ctx envC f
      pure (mergeMoveEnvs envT envF)
    | .call [fn] _ args =>
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur a
      if let some fi := ctx.sym.fnByMangled.get? fn then
        checkCallByValMoveOnly ctx.sym fi.params args
      else if let some (_, ciCtor) := findCtorByMangled ctx.sym fn then
        checkCallByValMoveOnly ctx.sym ciCtor.params args
      else if fn.endsWith "__val" || fn.endsWith "__mem" then
        let stem := (fn.dropEnd 5).toString
        if let some (_, ciCtor) := findCtorByMangled ctx.sym stem then
          let cArgs := if fn.endsWith "__mem" then args.drop 1 else args
          checkCallByValMoveOnly ctx.sym ciCtor.params cArgs
      else if fn.endsWith "__sroa" then
        let stem := (fn.dropEnd 6).toString
        if let some (_, ciCtor) := findCtorByMangled ctx.sym stem then
          checkCallByValMoveOnly ctx.sym ciCtor.params args
      pure cur
    | .call _ _ args | .ctorCall _ args | .stdCall _ _ args | .tupleLit args =>
      let mut cur := env
      for a in args do
        cur ← checkMoveExpr ctx cur a
      pure cur
    | .callExpr callee args =>
      let env1 ← checkMoveExpr ctx env callee
      let mut cur := env1
      for a in args do
        cur ← checkMoveExpr ctx cur a
      pure cur
    | .lambda _ _ _ _ _ _ =>
      throw "internal error: unlowered lambda expression reached MoveSem"
    | .templateCall _ _ _ _ _ | .templateQualVar _ _ _ _ | .methodTemplateCall _ _ _ _ _
    | .sizeofPack _ | .packExpand _ | .foldExpr _ _ _ _ =>
      throw "internal error: uninstantiated template expression reached MoveSem"
    | .methodCall obj meth args =>
      let env1 ← checkMoveExpr ctx env obj
      let mut cur := env1
      for a in args do
        cur ← checkMoveExpr ctx cur a
      if let some (_, mi) := findMethodByMangled ctx.sym meth then
        checkCallByValMoveOnly ctx.sym mi.params args
      pure cur
    | .arrowMethodCall ptr meth args =>
      let env1 ← checkMoveExpr ctx env ptr
      let mut cur := env1
      for a in args do
        cur ← checkMoveExpr ctx cur a
      if let some (_, mi) := findMethodByMangled ctx.sym meth then
        checkCallByValMoveOnly ctx.sym mi.params args
      pure cur

  private partial def checkMoveLValRead (ctx : MoveCheckCtx) (env : MoveEnv) (lv : CppLVal) :
      Except String MoveEnv := do
    match lv with
    | .var nm =>
      requireVarLive env nm
      pure env
    | .deref p | .arrow p _ | .exprDot p _ =>
      checkMoveExpr ctx env p
    | .index a i =>
      let env1 ← checkMoveExpr ctx env a
      checkMoveExpr ctx env1 i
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
          curCtx := { curCtx with localTys := curCtx.localTys.insert nm ty }
          curEnv := curEnv.insert nm .live
        | .structBindDecl _ _ vars _ =>
          for v in vars do
            if !v.isDiscard then curEnv := curEnv.insert v.name .live
        | _ => pure ()
    pure (curCtx, curEnv, reach)

  private partial def checkMoveLoopFixpoint (ctx : MoveCheckCtx) (env0 : MoveEnv) (reach0 : Bool)
      (cond? : Option CppExpr) (step? : Option CppStmt) (body : CppStmt)
      (isDoWhile : Bool := false) :
      Except String (MoveEnv × Bool × Std.HashMap String (List MoveEnv)) := do
    let runOnce (inEnv : MoveEnv) (gotosIn : Std.HashMap String (List MoveEnv)) :
        Except String (MoveEnv × List MoveEnv × MoveEnv × Std.HashMap String (List MoveEnv)) := do
      let loopCtx : MoveCheckCtx := {
        ctx with breakEnvs := [], contEnvs := [], outGotoEnvs := gotosIn
      }
      if isDoWhile then
        let (c1, envB, ftB) ← checkMoveStmt loopCtx inEnv reach0 body
        let preCondEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        let envPreCond := match preCondEnvs with
          | [] => inEnv
          | h :: tl => tl.foldl mergeMoveEnvs h
        let envAfterCond ← match cond? with
          | some ce =>
            if !preCondEnvs.isEmpty then checkMoveExpr c1 envPreCond ce else pure envPreCond
          | none => pure envPreCond
        pure (envAfterCond, c1.breakEnvs, envAfterCond, c1.outGotoEnvs)
      else
        let envC ← match cond? with
          | some ce => if reach0 then checkMoveExpr loopCtx inEnv ce else pure inEnv
          | none => pure inEnv
        let (c1, envB, ftB) ← checkMoveStmt loopCtx envC reach0 body
        let preStepEnvs := (if ftB then [envB] else []) ++ c1.contEnvs
        let (envBack, gotosOut) ← match preStepEnvs with
          | [] => pure (envC, c1.outGotoEnvs)
          | h :: tl =>
            let joined := tl.foldl mergeMoveEnvs h
            match step? with
            | some stS =>
              let (cSt, envSt, _) ← checkMoveStmt c1 joined true stS
              pure (envSt, cSt.outGotoEnvs)
            | none => pure (joined, c1.outGotoEnvs)
        pure (envC, c1.breakEnvs, envBack, gotosOut)
    let (_, _, back1, _) ← runOnce env0 ctx.outGotoEnvs
    let headerEnv := if reach0 then mergeMoveEnvs env0 (restrictMoveEnv env0 back1) else env0
    let (condExitEnv, brkEnvs2, _, gotos2) ← runOnce headerEnv ctx.outGotoEnvs
    let exitEnvs : List MoveEnv :=
      (if reach0 && cond?.isSome then [condExitEnv] else []) ++ brkEnvs2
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
      let (c', envAfter, ft) ← checkMoveStmtList ctx env reach ss
      let outCtx := {
        ctx with
        breakEnvs := c'.breakEnvs, contEnvs := c'.contEnvs, outGotoEnvs := c'.outGotoEnvs
      }
      pure (outCtx, restrictMoveEnv env envAfter, ft)
    | .decl ty nm init =>
      let env1 ← match init with
        | .zeroInit => pure env
        | .expr e => checkMoveExpr ctx env e
        | .ctorArgs es =>
          let mut cur := env
          for e in es do cur ← checkMoveExpr ctx cur e
          pure cur
      let ctx' := { ctx with localTys := ctx.localTys.insert nm ty }
      pure (ctx', env1.insert nm .live, true)
    | .autoDecl ty nm e =>
      let env1 ← checkMoveExpr ctx env e
      let ctx' := { ctx with localTys := ctx.localTys.insert nm ty }
      pure (ctx', env1.insert nm .live, true)
    | .ctorDecl ty nm args =>
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur a
      let ctx' := { ctx with localTys := ctx.localTys.insert nm ty }
      pure (ctx', cur.insert nm .live, true)
    | .structBindDecl _ _ vars e =>
      let mut cur ← checkMoveExpr ctx env e
      for v in vars do
        if !v.isDiscard then cur := cur.insert v.name .live
      pure (ctx, cur, true)
    | .assign (.var nm) none rhs =>
      -- Whole-variable reassignment restores `.live` after evaluating `rhs`!
      let env1 ← checkMoveExpr ctx env rhs
      pure (ctx, env1.insert nm .live, true)
    | .assign (.var nm) (some _) rhs =>
      requireVarLive env nm
      let env1 ← checkMoveExpr ctx env rhs
      pure (ctx, env1, true)
    | .assign lv _ rhs =>
      let env1 ← checkMoveLValRead ctx env lv
      let env2 ← checkMoveExpr ctx env1 rhs
      pure (ctx, env2, true)
    | .incDec lv _ =>
      let env1 ← checkMoveLValRead ctx env lv
      pure (ctx, env1, true)
    | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _ =>
      let env1 ← checkMoveExpr ctx env e
      pure (ctx, env1, true)
    | .callStmt tgts [fn] _ args =>
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur a
      if let some fi := ctx.sym.fnByMangled.get? fn then
        checkCallByValMoveOnly ctx.sym fi.params args
      let mut ctx' := ctx
      for t in tgts do
        match t with
        | .discard => pure ()
        | .decl dty nm =>
          ctx' := { ctx' with localTys := ctx'.localTys.insert nm dty }
          cur := cur.insert nm .live
        | .lval (.var nm) =>
          cur := cur.insert nm .live
        | .lval lv =>
          cur ← checkMoveLValRead ctx' cur lv
      pure (ctx', cur, true)
    | .callStmt _ _ _ args =>
      let mut cur := env
      for a in args do cur ← checkMoveExpr ctx cur a
      pure (ctx, cur, true)
    | .ifStmt cond thn els? =>
      let envC ← if reach then checkMoveExpr ctx env cond else pure env
      let (cT, envT, ftT) ← checkMoveStmt ctx envC reach thn
      let nextCtx0 : MoveCheckCtx := {
        ctx with
        breakEnvs := cT.breakEnvs, contEnvs := cT.contEnvs, outGotoEnvs := cT.outGotoEnvs
      }
      let (cE, envE, ftE) ←
        match els? with
        | some els => checkMoveStmt nextCtx0 envC reach els
        | none => pure (nextCtx0, envC, reach)
      let outCtx := {
        ctx with
        breakEnvs := cE.breakEnvs, contEnvs := cE.contEnvs, outGotoEnvs := cE.outGotoEnvs
      }
      let res :=
        match ftT, ftE with
        | true, true => (outCtx, mergeMoveEnvs envT envE, true)
        | true, false => (outCtx, envT, true)
        | false, true => (outCtx, envE, true)
        | false, false => (outCtx, envC, false)
      pure res
    | .whileStmt cond body =>
      let (envOut, ft, gotosOut) ← checkMoveLoopFixpoint ctx env reach (some cond) none body false
      pure ({ ctx with outGotoEnvs := gotosOut }, envOut, ft)
    | .doWhileStmt body cond =>
      let (envOut, ft, gotosOut) ← checkMoveLoopFixpoint ctx env reach (some cond) none body true
      pure ({ ctx with outGotoEnvs := gotosOut }, envOut, ft)
    | .forStmt init? cond? step? body =>
      let (forCtx, envInit, ftI) ← match init? with
        | some (.block ss) => checkMoveStmtList ctx env reach ss
        | some i => checkMoveStmt ctx env reach i
        | none => pure (ctx, env, reach)
      let (envLoopOut, ft, gotosOut) ←
        checkMoveLoopFixpoint forCtx envInit ftI cond? step? body false
      pure ({ ctx with outGotoEnvs := gotosOut }, restrictMoveEnv env envLoopOut, ft)
    | .switchStmt scrut arms =>
      let envS ← if reach then checkMoveExpr ctx env scrut else pure env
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
          ctx with breakEnvs := [], contEnvs := outConts, outGotoEnvs := outGotos
        }
        let (cA, envA, ftA) ← checkMoveStmtList armCtx armEnv armReach arm.body
        outConts := cA.contEnvs
        outGotos := cA.outGotoEnvs
        brkExits := brkExits ++ cA.breakEnvs
        fallEnv? := if ftA then some (restrictMoveEnv envS envA) else none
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
      for v in vals do cur ← checkMoveExpr ctx cur v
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
def checkMoveBody (sym : SymbolTable) (params : List ParamDecl) (body : List CppStmt) :
    Except String Unit := do
  let mut initEnv : MoveEnv := {}
  let mut initTys : Std.HashMap String QualType := {}
  for p in params do
    if let some nm := p.name then
      initEnv := initEnv.insert nm .live
      initTys := initTys.insert nm p.ty
  runMoveStmtListFixpoint { sym, localTys := initTys } initEnv body

/-- Run `checkMoveUseAfterMove` across every function, method, constructor, and destructor
in `unit`, rejecting use-after-move at compile time. -/
def checkMoveUseAfterMove (sym : SymbolTable) (unit : CppUnit) : Except String Unit := do
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if let some body := fd.body then
        checkMoveBody sym fd.params body
    | .classDecl cd =>
      if !cd.isForwardDecl then
        for m in cd.methods do
          if let some body := m.body then
            checkMoveBody sym m.params body
        for c in cd.ctors do
          if !c.isDeleted then
            if let some body := c.body then
              let mut env0 : MoveEnv := {}
              let mut tys0 : Std.HashMap String QualType := {}
              for p in c.params do
                if let some nm := p.name then
                  env0 := env0.insert nm .live
                  tys0 := tys0.insert nm p.ty
              let mctx : MoveCheckCtx := { sym, localTys := tys0 }
              for mi in c.inits do
                for a in mi.args do
                  env0 ← checkMoveExpr mctx env0 a
              runMoveStmtListFixpoint mctx env0 body
        for aop in cd.assignOps do
          if !aop.isDeleted && !aop.isDefaulted then
            if let some body := aop.body then
              checkMoveBody sym [aop.param] body
        if let some dt := cd.dtor then
          if let some body := dt.body then
            checkMoveBody sym [] body
    | _ => pure ()

/-! ## 4. Typechecking `AssignOpDecl` Bodies & Pre-RAII Move Lowering (`lowerMovesPreRaii`) -/

/-- Check all user-written `operator=(T && other)` bodies with `hooks` so member accesses,
method calls, and `private:` visibility are resolved prior to inlining. -/
def checkMoveAssignBodies (hooks : ResolveHooks) (sym : SymbolTable) (unit : CppUnit)
    (mt : MoveTable) : Except String MoveTable := do
  let mut specs := mt.specs
  for d in unit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        if let some ci := sym.classes.get? cd.name then
          if let some spec0 := specs.get? cd.name then
            let checkedMc? := cd.ctors.find? fun c =>
              !c.isDeleted && isMoveCtorSig sym cd.name c.params
            let mut spec := {
              spec0 with moveCtorDecl := checkedMc?.orElse fun () => spec0.moveCtorDecl
            }
            if let some aop := spec.moveAssignDecl then
              if !aop.isDefaulted && !aop.isDeleted then
                if let some rawBody := aop.body then
                  -- Rewrite `this != &other` / `this == &other` to sentinel `__cpp_self_ne_other`
                  -- before `ConstRef` rejects `&other` on non-mem parameter!
                  let pNm := aop.param.name.getD "other"
                  let shieldSelfCmp : CppExpr → CppExpr := fun e =>
                    let rec go : CppExpr → CppExpr
                      | .binary .ne .thisExpr (.unary .addrOf (.var v)) =>
                        if v == pNm then .stdCall "__cpp_self_ne" [] []
                        else .binary .ne .thisExpr (.unary .addrOf (.var v))
                      | .binary .ne (.unary .addrOf (.var v)) .thisExpr =>
                        if v == pNm then .stdCall "__cpp_self_ne" [] []
                        else .binary .ne (.unary .addrOf (.var v)) .thisExpr
                      | .binary .eq .thisExpr (.unary .addrOf (.var v)) =>
                        if v == pNm then .unary .lognot (.stdCall "__cpp_self_ne" [] [])
                        else .binary .eq .thisExpr (.unary .addrOf (.var v))
                      | .binary .eq (.unary .addrOf (.var v)) .thisExpr =>
                        if v == pNm then .unary .lognot (.stdCall "__cpp_self_ne" [] [])
                        else .binary .eq (.unary .addrOf (.var v)) .thisExpr
                      | .unary op s => .unary op (go s)
                      | .binary op l r => .binary op (go l) (go r)
                      | .ternary c t f => .ternary (go c) (go t) (go f)
                      | other => other
                    go e
                  let rec shieldStmt : CppStmt → CppStmt
                    | .block ss => .block (ss.map shieldStmt)
                    | .ifStmt c t e? =>
                      .ifStmt (shieldSelfCmp c) (shieldStmt t) (e?.map shieldStmt)
                    | .retStmt [.unary .deref .thisExpr] => .retStmt []
                    | other => other
                  let shielded := rawBody.map shieldStmt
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
                  checkMoveBody sym [aop.param] checkedBody
                  spec := {
                    spec with moveAssignDecl := some { aop with body := some checkedBody }
                  }
            specs := specs.insert cd.name spec
  pure { specs }

/-- Internal marker statements preserved across `ClassRaii.insertRaiiDtors` (and automatically
alpha-renamed by `ClassRaii.renameExpr` on shadowed RAII locals!). -/
private def mkMarkDead (varNm : String) : CppStmt :=
  .exprStmt (.stdCall "__cpp_mv_dead" [] [.var varNm])

private def mkMarkLive (varNm : String) : CppStmt :=
  .exprStmt (.stdCall "__cpp_mv_live" [] [.var varNm])

private partial def emitZeroQualField (sym : SymbolTable) (lv : CppLVal) (qt : QualType)
    (fuel : Nat := 16) : List CppStmt :=
  if fuel == 0 then []
  else match nonUnionClassOfQualType? sym qt with
    | some subCls =>
      match sym.classes.get? subCls with
      | some ci =>
        if ci.isUnion then []
        else ci.fields.flatMap fun fi =>
          emitZeroQualField sym (.dot lv fi.name) fi.ty (fuel - 1)
      | none => []
    | none =>
      match qt.ty with
      | .array elem (some n) =>
        (List.range n).flatMap fun i =>
          emitZeroQualField sym (.index (regDotLValToExprMove lv) (.intLit (Int.ofNat i) .ull true))
            elem (fuel - 1)
      | .array _ none => []
      | _ => [CppStmt.assign lv none (zeroExprForQualType sym qt)]
where
  regDotLValToExprMove : CppLVal → CppExpr
    | .var nm => .var nm
    | .dot b f => .field (regDotLValToExprMove b) f
    | .arrow p f => .arrow p f
    | .deref p => .unary .deref p
    | .index a i => .index a i
    | .exprDot b f => .field b f

/-- Emit recursive field-zeroing statements on moved-from variable `varNm` of class `clsCanon`. -/
private partial def emitZeroClassFields (sym : SymbolTable) (baseLVal : CppLVal)
    (clsCanon : String) (fuel : Nat := 16) : List CppStmt :=
  emitZeroQualField sym baseLVal (QualType.plain (.structTag [clsCanon] false)) fuel

/- Rewrite `this->...` -> `dstExpr....` / `dstLv....` and `other` -> `srcVar` inside an inlined
move ctor or move assignment body. -/
mutual
  private partial def substMoveBodyExprGen (dstExpr : CppExpr) (srcVar otherParam : String)
      (selfNeVal : Bool) (e : CppExpr) : CppExpr :=
    let ge := substMoveBodyExprGen dstExpr srcVar otherParam selfNeVal
    match e with
    | .stdCall "__cpp_self_ne" [] [] => .boolLit selfNeVal
    | .var nm => if nm == otherParam then .var srcVar else .var nm
    | .arrow .thisExpr fld => .field dstExpr fld
    | .arrowMethodCall .thisExpr m args =>
      .methodCall dstExpr m (args.map ge)
    | .cast t s => .cast t (ge s)
    | .staticCast t s => .staticCast t (ge s)
    | .reinterpretCast t s => .reinterpretCast t (ge s)
    | .sizeofExpr s => .sizeofExpr (ge s)
    | .unary op s => .unary op (ge s)
    | .binary op l r => .binary op (ge l) (ge r)
    | .ternary c t f => .ternary (ge c) (ge t) (ge f)
    | .field b fld => .field (ge b) fld
    | .arrow p fld => .arrow (ge p) fld
    | .index a i => .index (ge a) (ge i)
    | .call fn isG as => .call fn isG (as.map ge)
    | .methodCall o m as => .methodCall (ge o) m (as.map ge)
    | .arrowMethodCall p m as => .arrowMethodCall (ge p) m (as.map ge)
    | .ctorCall ty as => .ctorCall ty (as.map ge)
    | .stdMove s => .stdMove (ge s)
    | .stdCall fn ts as => .stdCall fn ts (as.map ge)
    | .optSome t? v => .optSome t? (ge v)
    | .expOk o? e? v? => .expOk o? e? (v?.map ge)
    | .expErr o? e? v => .expErr o? e? (ge v)
    | .spanMake t? p n => .spanMake t? (ge p) (ge n)
    | .tupleLit es => .tupleLit (es.map ge)
    | other => other

  private partial def substMoveBodyLValGen (dstExpr : CppExpr) (dstLv : CppLVal)
      (srcVar otherParam : String) (selfNeVal : Bool) (lv : CppLVal) : CppLVal :=
    let ge := substMoveBodyExprGen dstExpr srcVar otherParam selfNeVal
    let gl := substMoveBodyLValGen dstExpr dstLv srcVar otherParam selfNeVal
    match lv with
    | .var nm => if nm == otherParam then .var srcVar else .var nm
    | .arrow .thisExpr fld => .dot dstLv fld
    | .deref p => .deref (ge p)
    | .arrow p fld => .arrow (ge p) fld
    | .index a i => .index (ge a) (ge i)
    | .dot b fld => .dot (gl b) fld
    | .exprDot b fld => .exprDot (ge b) fld

  private partial def substMoveBodyStmtGen (dstExpr : CppExpr) (dstLv : CppLVal)
      (srcVar otherParam : String) (selfNeVal : Bool) (s : CppStmt) : CppStmt :=
    let ge := substMoveBodyExprGen dstExpr srcVar otherParam selfNeVal
    let gl := substMoveBodyLValGen dstExpr dstLv srcVar otherParam selfNeVal
    let gs := substMoveBodyStmtGen dstExpr dstLv srcVar otherParam selfNeVal
    match s with
    | .block ss => .block (ss.map gs)
    | .decl ty nm (.expr e) => .decl ty nm (.expr (ge e))
    | .decl ty nm (.ctorArgs as) => .decl ty nm (.ctorArgs (as.map ge))
    | .autoDecl ty nm e => .autoDecl ty nm (ge e)
    | .ctorDecl ty nm as => .ctorDecl ty nm (as.map ge)
    | .assign lv op? rhs => .assign (gl lv) op? (ge rhs)
    | .incDec lv isInc => .incDec (gl lv) isInc
    | .exprStmt e => .exprStmt (ge e)
    | .callStmt tgts fn isG args =>
      let tgts' := tgts.map fun
        | .lval lv => CppCallTarget.lval (gl lv)
        | other => other
      .callStmt tgts' fn isG (args.map ge)
    | .ifStmt c t e? => .ifStmt (ge c) (gs t) (e?.map gs)
    | .whileStmt c b => .whileStmt (ge c) (gs b)
    | .doWhileStmt b c => .doWhileStmt (gs b) (ge c)
    | .forStmt i? c? st? b => .forStmt (i?.map gs) (c?.map ge) (st?.map gs) (gs b)
    | .switchStmt sc arms =>
      .switchStmt (ge sc)
        (arms.map fun a => { a with vals := a.vals.map ge, body := a.body.map gs })
    | .retStmt [] => .empty
    | .retStmt vs => .retStmt (vs.map ge)
    | .labelStmt l inner => .labelStmt l (gs inner)
    | .assumeStmt c => .assumeStmt (ge c)
    | .checkStmt c ln => .checkStmt (ge c) ln
    | .assertStmt c ln => .assertStmt (ge c) ln
    | other => other
end

private def substMoveBodyExpr (dstVar srcVar otherParam : String) (selfNeVal : Bool)
    (e : CppExpr) : CppExpr :=
  substMoveBodyExprGen (.var dstVar) srcVar otherParam selfNeVal e

private def substMoveBodyStmt (dstVar srcVar otherParam : String) (selfNeVal : Bool)
    (s : CppStmt) : CppStmt :=
  substMoveBodyStmtGen (.var dstVar) (.var dstVar) srcVar otherParam selfNeVal s

private partial def emitTransferQualField (sym : SymbolTable) (dstLv : CppLVal)
    (srcExpr : CppExpr) (qt : QualType) (fuel : Nat := 16) : List CppStmt :=
  if fuel == 0 then []
  else match nonUnionClassOfQualType? sym qt with
    | some subCls =>
      match sym.classes.get? subCls with
      | none => []
      | some ci =>
        ci.fields.flatMap fun fi =>
          emitTransferQualField sym (.dot dstLv fi.name) (.field srcExpr fi.name) fi.ty (fuel - 1)
    | none =>
      match qt.ty with
      | .array elem (some n) =>
        (List.range n).flatMap fun i =>
          let idxE := CppExpr.intLit (Int.ofNat i) .ull true
          emitTransferQualField sym (.index (lvalToExprMove dstLv) idxE) (.index srcExpr idxE)
            elem (fuel - 1)
      | .array _ none => []
      | _ => [CppStmt.assign dstLv none srcExpr]
where
  lvalToExprMove : CppLVal → CppExpr
    | .var nm => .var nm
    | .dot b f => .field (lvalToExprMove b) f
    | .arrow p f => .arrow p f
    | .deref p => .unary .deref p
    | .index a i => .index a i
    | .exprDot b f => .field b f

/-- Emit statements transferring fields from `srcExpr`/`srcLVal` into `dstLVal` (memberwise). -/
private partial def emitMemberwiseTransfer (sym : SymbolTable) (dstLv : CppLVal)
    (srcExpr : CppExpr) (clsCanon : String) (fuel : Nat := 16) : List CppStmt :=
  emitTransferQualField sym dstLv srcExpr (QualType.plain (.structTag [clsCanon] false)) fuel

/-- Expand move-construction of local `dstNm : rty` (`clsCanon`) from local `srcNm`. -/
private def emitMoveConstructFromVar (sym : SymbolTable) (mt : MoveTable)
    (rty : QualType) (clsCanon dstNm srcNm : String) (declareDst : Bool := true) :
    List CppStmt := Id.run do
  let declHead : List CppStmt :=
    if declareDst then [.decl rty dstNm .zeroInit] else []
  let some ci := sym.classes.get? clsCanon
    | return [.decl rty dstNm (.expr (.var srcNm)), mkMarkDead srcNm]
  let spec? := mt.specs.get? clsCanon
  match spec?.bind (·.moveCtorDecl) with
  | some mc =>
    if mc.isDefaulted then
      return declHead ++
        emitMemberwiseTransfer sym (.var dstNm) (.var srcNm) clsCanon ++
        emitZeroClassFields sym (.var srcNm) clsCanon ++
        [mkMarkDead srcNm]
    let otherNm := (mc.params.head?.bind (·.name)).getD "other"
    let mut initStmts : List CppStmt := []
    for fi in ci.fields do
      let mi? := mc.inits.find? (·.fieldName == fi.name)
      match nonUnionClassOfQualType? sym fi.ty with
      | some subCls =>
        initStmts := initStmts ++
          emitMemberwiseTransfer sym (.dot (.var dstNm) fi.name)
            (.field (.var srcNm) fi.name) subCls ++
          emitZeroClassFields sym (.dot (.var srcNm) fi.name) subCls
      | none =>
        match mi?.bind (·.args.head?) with
        | some ie =>
          let ie' := substMoveBodyExpr dstNm srcNm otherNm true ie
          initStmts := initStmts ++ [.assign (.dot (.var dstNm) fi.name) none ie']
        | none => pure ()
    let bodyStmts := (mc.body.getD []).map (substMoveBodyStmt dstNm srcNm otherNm true)
    return declHead ++ initStmts ++ bodyStmts ++ [mkMarkDead srcNm]
  | none =>
    return declHead ++
      emitMemberwiseTransfer sym (.var dstNm) (.var srcNm) clsCanon ++
      emitZeroClassFields sym (.var srcNm) clsCanon ++
      [mkMarkDead srcNm]

/-- Expand move-assignment `dstNm = std::move(srcNm)` on class `clsCanon`. -/
private def emitMoveAssignFromVar (sym : SymbolTable) (mt : MoveTable)
    (clsCanon dstNm srcNm : String) : List CppStmt := Id.run do
  if dstNm == srcNm then
    return []
  let some ci := sym.classes.get? clsCanon
    | return [.assign (.var dstNm) none (.var srcNm), mkMarkDead srcNm, mkMarkLive dstNm]
  let spec? := mt.specs.get? clsCanon
  match spec?.bind (·.moveAssignDecl) with
  | some ma =>
    if !ma.isDefaulted then
      let otherNm := ma.param.name.getD "other"
      let bodyStmts := (ma.body.getD []).map (substMoveBodyStmt dstNm srcNm otherNm true)
      return bodyStmts ++ [mkMarkDead srcNm, mkMarkLive dstNm]
  | none => pure ()
  -- Defaulted / implicit memberwise move assignment:
  -- Destroy old `dstNm` if currently live (guarded via `__cpp_cond_dtor`), transfer, zero `srcNm`!
  let oldDtor : List CppStmt :=
    match ci.dtorMangledName with
    | some dm => [.exprStmt (.stdCall "__cpp_cond_dtor" [] [.var dstNm, .var dm])]
    | none => []
  return oldDtor ++
    emitMemberwiseTransfer sym (.var dstNm) (.var srcNm) clsCanon ++
    emitZeroClassFields sym (.var srcNm) clsCanon ++
    [mkMarkDead srcNm, mkMarkLive dstNm]

private structure MoveLowerState where
  sym : SymbolTable
  mt : MoveTable
  enclosingClass? : Option String := none
  freshId : Nat := 0
  localTys : Std.HashMap String QualType := {}
  preStmts : List CppStmt := []

private abbrev MoveLowerM := StateT MoveLowerState (Except String)

private def freshMoveTmp (pfx : String) : MoveLowerM String := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure s!"__cpp_mv_{pfx}_{st.freshId}"

private def emitMovePre (s : CppStmt) : MoveLowerM Unit :=
  modify fun st => { st with preStmts := st.preStmts ++ [s] }

private def withIsolatedMovePre {α : Type} (act : MoveLowerM α) :
    MoveLowerM (List CppStmt × α) := do
  let saved := (← get).preStmts
  modify fun st => { st with preStmts := [] }
  let res ← act
  let pre := (← get).preStmts
  modify fun st => { st with preStmts := saved }
  pure (pre, res)

private partial def stripRValRefType (qt : QualType) : QualType :=
  match qt.ty with
  | .rvalRef inner => { stripRValRefType inner with isConst := false }
  | .ptr inner => { qt with ty := .ptr (stripRValRefType inner) }
  | .ref inner => { qt with ty := .ref (stripRValRefType inner) }
  | .tuple ts => { qt with ty := .tuple (ts.map stripRValRefType) }
  | _ => qt

private partial def moveLValToExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .deref p => .unary .deref p
  | .arrow p f => .arrow p f
  | .index a i => .index a i
  | .dot b f => .field (moveLValToExpr b) f
  | .exprDot b f => .field b f

private partial def exprToMoveLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p f => some (.arrow p f)
  | .index a i => some (.index a i)
  | .field b f =>
    match exprToMoveLVal? b with
    | some blv => some (.dot blv f)
    | none => some (.exprDot b f)
  | _ => none

private partial def isMoveLValMemBacked (st : MoveLowerState) : CppLVal → Bool
  | .var nm => (st.localTys.get? nm).any (·.isAnyRef)
  | .deref _ | .index _ _ => true
  | .arrow .thisExpr _ =>
    match st.enclosingClass?.bind st.sym.classes.get? with
    | some ci => ci.kind == .memOnly
    | none => true
  | .arrow _ _ => true
  | .dot b _ => isMoveLValMemBacked st b
  | .exprDot b _ =>
    match b with
    | .call [fn] _ _ => (st.sym.fnByMangled.get? fn).any (·.retTy.isAnyRef)
    | .methodCall _ m _ | .arrowMethodCall _ m _ =>
      (findMethodByMangled st.sym m).any (·.2.retTy.isAnyRef)
    | _ => false

mutual
  private partial def inferMoveExprTy (st : MoveLowerState) : CppExpr → Option QualType
    | .var nm => (st.localTys.get? nm).map (fun t => (stripRValRefType t).stripRef)
    | .thisExpr =>
      st.enclosingClass?.map fun cls =>
        QualType.plain (.ptr (QualType.plain (.structTag [cls] false)))
    | .cast t _ | .staticCast t _ | .reinterpretCast t _ | .ctorCall t _ =>
      some ((stripRValRefType t).stripRef)
    | .unary .deref p =>
      (inferMoveExprTy st p).bind fun pt =>
        match pt.stripRef.ty with | .ptr elem => some (stripRValRefType elem) | _ => none
    | .unary .addrOf sub =>
      (inferMoveExprTy st sub).map fun et => QualType.plain (.ptr et.stripRef)
    | .binary .add a b =>
      match inferMoveExprTy st a, inferMoveExprTy st b with
      | some ta, _ => if ta.stripRef.isPtr then some ta.stripRef else inferMoveExprTy st b
      | none, some tb => if tb.stripRef.isPtr then some tb.stripRef else none
      | _, _ => none
    | .binary .sub a _ =>
      (inferMoveExprTy st a).bind fun ta =>
        if ta.stripRef.isPtr then some ta.stripRef else none
    | .index a _ =>
      (inferMoveExprTy st a).bind fun aty =>
        match aty.stripRef.ty with
        | .ptr elem | .array elem _ | .span elem => some (stripRValRefType elem)
        | _ => none
    | .arrow p fld =>
      (inferMoveExprTy st p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr inner =>
          (classNameOfQualType? st.sym inner).bind fun cls =>
            (st.sym.classes.get? cls).bind fun ci =>
              (ci.fields.find? (·.name == fld)).map fun fi => stripRValRefType fi.ty
        | _ => none
    | .field b fld =>
      (inferMoveExprTy st b).bind fun bt =>
        (classNameOfQualType? st.sym bt.stripRef).bind fun cls =>
          (st.sym.classes.get? cls).bind fun ci =>
            (ci.fields.find? (·.name == fld)).map fun fi => stripRValRefType fi.ty
    | .call [fn] _ _ =>
      (st.sym.fnByMangled.get? fn).map fun fi => (stripRValRefType fi.retTy).stripRef
    | .methodCall _ m _ | .arrowMethodCall _ m _ =>
      (findMethodByMangled st.sym m).map fun (_, mi) => (stripRValRefType mi.retTy).stripRef
    | .stdCall "__cpp_span_data" [elem] _ =>
      some (QualType.plain (.ptr (stripRValRefType elem)))
    | .stdMove sub => inferMoveExprTy st sub
    | _ => none

  private partial def inferMoveLValTy (st : MoveLowerState) : CppLVal → Option QualType
    | .var nm => (st.localTys.get? nm).map (fun t => (stripRValRefType t).stripRef)
    | .deref p =>
      (inferMoveExprTy st p).bind fun pt =>
        match pt.stripRef.ty with | .ptr elem => some (stripRValRefType elem) | _ => none
    | .arrow p fld =>
      (inferMoveExprTy st p).bind fun pt =>
        match pt.stripRef.ty with
        | .ptr inner =>
          (classNameOfQualType? st.sym inner).bind fun cls =>
            (st.sym.classes.get? cls).bind fun ci =>
              (ci.fields.find? (·.name == fld)).map fun fi => stripRValRefType fi.ty
        | _ => none
    | .index a _ =>
      (inferMoveExprTy st a).bind fun aty =>
        match aty.stripRef.ty with
        | .ptr elem | .array elem _ | .span elem => some (stripRValRefType elem)
        | _ => none
    | .dot b fld =>
      (inferMoveLValTy st b).bind fun bt =>
        (classNameOfQualType? st.sym bt.stripRef).bind fun cls =>
          (st.sym.classes.get? cls).bind fun ci =>
            (ci.fields.find? (·.name == fld)).map fun fi => stripRValRefType fi.ty
    | .exprDot b fld =>
      (inferMoveExprTy st b).bind fun bt =>
        (classNameOfQualType? st.sym bt.stripRef).bind fun cls =>
          (st.sym.classes.get? cls).bind fun ci =>
            (ci.fields.find? (·.name == fld)).map fun fi => stripRValRefType fi.ty
end

/-- Emit live-target move-assignment from temporary `tmp` into an arbitrary `dstLv` (`dstTy` /
`clsCanon`), binding a single `T &` reference when `dstLv` is memory-backed so address/index
side effects execute once. -/
private def emitMoveAssignToLVal (st : MoveLowerState) (dstTy : QualType) (clsCanon : String)
    (ci : ClassInfo) (dstLv : CppLVal) (tmp : String) : MoveLowerM (List CppStmt) := do
  let spec? := st.mt.specs.get? clsCanon
  if isMoveLValMemBacked st dstLv then
    let (dstRef, bindDst) ← match dstLv with
      | .var refNm => pure (refNm, [])
      | _ =>
        let rNm ← freshMoveTmp "dref"
        let refTy := QualType.plain (.ref { dstTy.stripRef with isConst := false })
        pure (rNm, [CppStmt.decl refTy rNm (.expr (moveLValToExpr dstLv))])
    match spec?.bind (·.moveAssignDecl) with
    | some ma =>
      if !ma.isDefaulted then
        let otherNm := ma.param.name.getD "other"
        let bodyStmts := (ma.body.getD []).map (substMoveBodyStmt dstRef tmp otherNm true)
        return bindDst ++ bodyStmts ++ [mkMarkDead tmp]
    | none => pure ()
    let oldDtor : List CppStmt :=
      match ci.dtorMangledName with
      | some dm => [.exprStmt (.methodCall (.var dstRef) dm [])]
      | none => []
    pure (bindDst ++ oldDtor ++
      emitMemberwiseTransfer st.sym (.var dstRef) (.var tmp) clsCanon ++
      emitZeroClassFields st.sym (.var tmp) clsCanon ++ [mkMarkDead tmp])
  else
    let dstE := moveLValToExpr dstLv
    match spec?.bind (·.moveAssignDecl) with
    | some ma =>
      if !ma.isDefaulted then
        let otherNm := ma.param.name.getD "other"
        let bodyStmts := (ma.body.getD []).map
          (substMoveBodyStmtGen dstE dstLv tmp otherNm true)
        return bodyStmts ++ [mkMarkDead tmp]
    | none => pure ()
    let oldDtor : List CppStmt :=
      match ci.dtorMangledName with
      | some dm => [.exprStmt (.methodCall dstE dm [])]
      | none => []
    pure (oldDtor ++
      emitMemberwiseTransfer st.sym dstLv (.var tmp) clsCanon ++
      emitZeroClassFields st.sym (.var tmp) clsCanon ++ [mkMarkDead tmp])

mutual
  private partial def lowerMoveExpr (e : CppExpr) : MoveLowerM CppExpr := do
    let st ← get
    match e with
    | .stdMove (.var srcNm) =>
      if let some lty := st.localTys.get? srcNm then
        let valTy := stripRValRefType lty.stripRef
        if let some clsCanon := classNameOfQualType? st.sym valTy then
          -- Materialize moved-out value into a non-RAII transfer temporary `__cpp_mvt_*`
          -- (flagged via `__cpp_mv_dead` immediately so `pruneMovedDtors` suppresses its dtor!)
          let tmp ← freshMoveTmp "xfer"
          let stmts := emitMoveConstructFromVar st.sym st.mt valTy clsCanon tmp srcNm true
          for s in stmts do emitMovePre s
          emitMovePre (mkMarkDead tmp)
          return .var tmp
      pure (.var srcNm)
    | .stdMove sub =>
      let sub' ← lowerMoveExpr sub
      let stNow ← get
      if isSyntacticLVal stNow.sym sub then
        if let some valTy := inferMoveExprTy stNow sub' then
          if let some clsCanon := classNameOfQualType? stNow.sym valTy then
            if let some ci := stNow.sym.classes.get? clsCanon then
              if ci.hasMoveCtor || ci.isMoveOnly || ci.needsDtor then
                let tmp ← freshMoveTmp "xfer"
                match exprToMoveLVal? sub' with
                | some srcLv =>
                  if isMoveLValMemBacked stNow srcLv then
                    let srcRef ← freshMoveTmp "sref"
                    let refTy := QualType.plain (.ref { valTy.stripRef with isConst := false })
                    emitMovePre (.decl refTy srcRef (.expr sub'))
                    for s in emitMoveConstructFromVar stNow.sym stNow.mt valTy clsCanon tmp
                        srcRef true do
                      emitMovePre s
                    emitMovePre (mkMarkDead tmp)
                    return .var tmp
                  else
                    emitMovePre (.decl valTy tmp .zeroInit)
                    for s in emitMemberwiseTransfer stNow.sym (.var tmp) sub' clsCanon do
                      emitMovePre s
                    for s in emitZeroClassFields stNow.sym srcLv clsCanon do
                      emitMovePre s
                    emitMovePre (mkMarkDead tmp)
                    return .var tmp
                | none => pure ()
      pure sub'
    | .stdCall "__cpp_ivec_moved" [] [.var szNm] =>
      emitMovePre (.assign (.var szNm) none (.intLit 0 .ull true))
      pure (.intLit 0 .none true)
    -- Direct call `C__ctor__rr_s_C__val(std::move(x))` / `__sroa(std::move(x))` from ClassRaii
    | .call [fn] isG [arg] =>
      let moveCtorCls? : Option String :=
        if fn.endsWith "__val" then
          let stem := (fn.dropEnd 5).toString
          (findCtorByMangled st.sym stem).bind fun (cls, cinfo) =>
            if isMoveCtorSig st.sym cls cinfo.params then some cls else none
        else if fn.endsWith "__sroa" then
          let stem := (fn.dropEnd 6).toString
          (findCtorByMangled st.sym stem).bind fun (cls, cinfo) =>
            if isMoveCtorSig st.sym cls cinfo.params then some cls else none
        else none
      if let some _ := moveCtorCls? then
        return ← lowerMoveExpr arg
      pure (.call [fn] isG [← lowerMoveExpr arg])
    | .cast t s => pure (.cast (stripRValRefType t) (← lowerMoveExpr s))
    | .staticCast t s => pure (.staticCast (stripRValRefType t) (← lowerMoveExpr s))
    | .reinterpretCast t s => pure (.reinterpretCast (stripRValRefType t) (← lowerMoveExpr s))
    | .sizeofTy t => pure (.sizeofTy (stripRValRefType t))
    | .sizeofExpr s => pure (.sizeofExpr (← lowerMoveExpr s))
    | .offsetof t fld => pure (.offsetof (stripRValRefType t) fld)
    | .unary op s => pure (.unary op (← lowerMoveExpr s))
    | .binary .logand l r =>
      let l' ← lowerMoveExpr l
      let (rPre, r') ← withIsolatedMovePre (lowerMoveExpr r)
      if rPre.isEmpty then pure (.binary .logand l' r')
      else
        let sc ← freshMoveTmp "sc"
        emitMovePre (.decl (QualType.plain .bool) sc (.expr (.boolLit false)))
        emitMovePre (.ifStmt l' (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary .logor l r =>
      let l' ← lowerMoveExpr l
      let (rPre, r') ← withIsolatedMovePre (lowerMoveExpr r)
      if rPre.isEmpty then pure (.binary .logor l' r')
      else
        let sc ← freshMoveTmp "sc"
        emitMovePre (.decl (QualType.plain .bool) sc (.expr (.boolLit true)))
        emitMovePre (.ifStmt (.unary .lognot l')
          (.block (rPre ++ [.assign (.var sc) none r'])) none)
        pure (.var sc)
    | .binary op l r => pure (.binary op (← lowerMoveExpr l) (← lowerMoveExpr r))
    | .ternary c t f =>
      let c' ← lowerMoveExpr c
      let (tPre, t') ← withIsolatedMovePre (lowerMoveExpr t)
      let (fPre, f') ← withIsolatedMovePre (lowerMoveExpr f)
      if tPre.isEmpty && fPre.isEmpty then pure (.ternary c' t' f')
      else throw "std::move of class object inside '?:' branch must be bound in an if/else"
    | .field b fld => pure (.field (← lowerMoveExpr b) fld)
    | .arrow p fld => pure (.arrow (← lowerMoveExpr p) fld)
    | .index a i => pure (.index (← lowerMoveExpr a) (← lowerMoveExpr i))
    | .call fn isG as => pure (.call fn isG (← as.mapM lowerMoveExpr))
    | .methodCall o m as => pure (.methodCall (← lowerMoveExpr o) m (← as.mapM lowerMoveExpr))
    | .arrowMethodCall p m as =>
      pure (.arrowMethodCall (← lowerMoveExpr p) m (← as.mapM lowerMoveExpr))
    | .ctorCall ty as =>
      pure (.ctorCall (stripRValRefType ty) (← as.mapM lowerMoveExpr))
    | .stdCall fn ts as =>
      pure (.stdCall fn (ts.map stripRValRefType) (← as.mapM lowerMoveExpr))
    | .optSome t? v => pure (.optSome (t?.map stripRValRefType) (← lowerMoveExpr v))
    | .optNone t? => pure (.optNone (t?.map stripRValRefType))
    | .expOk o? e? v? =>
      pure (.expOk (o?.map stripRValRefType) (e?.map stripRValRefType) (← v?.mapM lowerMoveExpr))
    | .expErr o? e? v =>
      pure (.expErr (o?.map stripRValRefType) (e?.map stripRValRefType) (← lowerMoveExpr v))
    | .spanMake t? p n =>
      pure (.spanMake (t?.map stripRValRefType) (← lowerMoveExpr p) (← lowerMoveExpr n))
    | .tupleLit es => pure (.tupleLit (← es.mapM lowerMoveExpr))
    | other => pure other

  private partial def lowerMoveLVal (lv : CppLVal) : MoveLowerM CppLVal := do
    match lv with
    | .var nm => pure (.var nm)
    | .deref p => pure (.deref (← lowerMoveExpr p))
    | .arrow p f => pure (.arrow (← lowerMoveExpr p) f)
    | .index a i => pure (.index (← lowerMoveExpr a) (← lowerMoveExpr i))
    | .dot b f => pure (.dot (← lowerMoveLVal b) f)
    | .exprDot b f => pure (.exprDot (← lowerMoveExpr b) f)

  private partial def lowerMoveStmtList (stmts : List CppStmt) :
      MoveLowerM (List CppStmt) := do
    let savedLocs := (← get).localTys
    let mut out : List CppStmt := []
    for s in stmts do
      let (pre, ss) ← withIsolatedMovePre (lowerMoveStmt s)
      out := out ++ pre ++ ss
    modify fun st => { st with localTys := savedLocs }
    pure out

  private partial def lowerMoveSingleBlock (s : CppStmt) : MoveLowerM CppStmt := do
    match s with
    | .block ss => pure (.block (← lowerMoveStmtList ss))
    | _ =>
      let ss ← lowerMoveStmtList [s]
      match ss with
      | [one] => pure one
      | many => pure (.block many)

  private partial def lowerMoveStmt (s : CppStmt) : MoveLowerM (List CppStmt) := do
    let st ← get
    match s with
    | .empty => pure [.empty]
    | .block ss => pure [.block (← lowerMoveStmtList ss)]
    | .decl rawTy nm init =>
      let ty := stripRValRefType rawTy
      modify fun s0 => { s0 with localTys := s0.localTys.insert nm ty }
      if !ty.isAnyRef then
        if let some clsCanon := classNameOfQualType? st.sym ty then
          -- Direct move construction `Cls nm = std::move(src);` or `Cls nm(std::move(src));`
          match init with
          | .expr (.stdMove (.var srcNm)) =>
            return emitMoveConstructFromVar st.sym st.mt ty clsCanon nm srcNm true
          | .ctorArgs [.call [ctorMangled] _ [.stdMove (.var srcNm)]] =>
            if let some (_, cinfo) := findCtorByMangled st.sym ctorMangled then
              if isMoveCtorSig st.sym clsCanon cinfo.params then
                return emitMoveConstructFromVar st.sym st.mt ty clsCanon nm srcNm true
          | .ctorArgs [.call [ctorMangled] _ [prvalArg]] =>
            if let some (_, cinfo) := findCtorByMangled st.sym ctorMangled then
              if isMoveCtorSig st.sym clsCanon cinfo.params then
                let arg' ← lowerMoveExpr prvalArg
                return [.decl ty nm (.expr arg')]
          | _ => pure ()
      let init' ← match init with
        | .zeroInit => pure CppInitVal.zeroInit
        | .expr e => pure (CppInitVal.expr (← lowerMoveExpr e))
        | .ctorArgs as => pure (CppInitVal.ctorArgs (← as.mapM lowerMoveExpr))
      pure [.decl ty nm init']
    | .assign (.var dstNm) none rhs =>
      if let some lty := st.localTys.get? dstNm then
        if let some clsCanon := classNameOfQualType? st.sym lty.stripRef then
          if let some ci := st.sym.classes.get? clsCanon then
            if ci.hasMoveAssign || ci.isMoveOnly || ci.needsDtor then
              if !lty.isAnyRef then
                match rhs with
                | .stdMove (.var srcNm) =>
                  return emitMoveAssignFromVar st.sym st.mt clsCanon dstNm srcNm
                | _ =>
                  let rhs' ← lowerMoveExpr rhs
                  let tmp ← freshMoveTmp "arhs"
                  let bindTmp : List CppStmt := [.decl lty tmp (.expr rhs')]
                  let assignStmts := emitMoveAssignFromVar st.sym st.mt clsCanon dstNm tmp
                  return bindTmp ++ assignStmts
              else
                let valTy := { lty.stripRef with isConst := false }
                let rhs' ← lowerMoveExpr rhs
                let tmp ← freshMoveTmp "arhs"
                let stNow ← get
                let assignStmts ←
                  emitMoveAssignToLVal stNow valTy clsCanon ci (.var dstNm) tmp
                return [.decl valTy tmp (.expr rhs')] ++ assignStmts
      let rhs' ← lowerMoveExpr rhs
      pure [.assign (.var dstNm) none rhs']
    | .assign lv none rhs =>
      let lv' ← lowerMoveLVal lv
      let rhs' ← lowerMoveExpr rhs
      let stNow ← get
      if let some lvTy := inferMoveLValTy stNow lv' then
        let valTy := { lvTy.stripRef with isConst := false }
        if let some clsCanon := classNameOfQualType? stNow.sym valTy then
          if let some ci := stNow.sym.classes.get? clsCanon then
            if ci.hasMoveAssign || ci.isMoveOnly || ci.needsDtor then
              let tmp ← freshMoveTmp "lrhs"
              let stCur ← get
              let assignStmts ← emitMoveAssignToLVal stCur valTy clsCanon ci lv' tmp
              return [.decl valTy tmp (.expr rhs')] ++ assignStmts
      pure [.assign lv' none rhs']
    | .assign lv op? rhs =>
      pure [.assign (← lowerMoveLVal lv) op? (← lowerMoveExpr rhs)]
    | .incDec lv isInc =>
      pure [.incDec (← lowerMoveLVal lv) isInc]
    | .exprStmt e =>
      let e' ← lowerMoveExpr e
      match e' with
      | .intLit 0 .none true => pure []
      | _ => pure [.exprStmt e']
    | .callStmt tgts fn isG args =>
      let args' ← args.mapM lowerMoveExpr
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          let dty' := stripRValRefType dty
          modify fun s0 => { s0 with localTys := s0.localTys.insert nm dty' }
          tgts' := tgts' ++ [.decl dty' nm]
        | .lval lv =>
          tgts' := tgts' ++ [.lval (← lowerMoveLVal lv)]
      pure [.callStmt tgts' fn isG args']
    | .retStmt [.stdMove (.var srcNm)] =>
      if let some lty := st.localTys.get? srcNm then
        if !lty.isRef then
          if (classNameOfQualType? st.sym lty).isSome then
            -- Transfer ownership straight out of `srcNm` into the return slot, suppressing
            -- `srcNm`'s destructor in this frame while running all other live RAII destructors!
            return [mkMarkDead srcNm, .retStmt [.var srcNm]]
      pure [.retStmt [.var srcNm]]
    | .retStmt vs =>
      pure [.retStmt (← vs.mapM lowerMoveExpr)]
    | .ifStmt c t e? =>
      let c' ← lowerMoveExpr c
      let t' ← lowerMoveSingleBlock t
      let e'? ← e?.mapM lowerMoveSingleBlock
      pure [.ifStmt c' t' e'?]
    | .whileStmt c b =>
      let c' ← lowerMoveExpr c
      let b' ← lowerMoveSingleBlock b
      pure [.whileStmt c' b']
    | .doWhileStmt b c =>
      let b' ← lowerMoveSingleBlock b
      let c' ← lowerMoveExpr c
      pure [.doWhileStmt b' c']
    | .forStmt i? c? st? b =>
      let savedLocs := st.localTys
      let i'? ← match i? with
        | none => pure none
        | some (.block ss) =>
          let ss' ← lowerMoveStmtList ss
          pure (some (match ss' with | [one] => one | many => .block many))
        | some s0 =>
          let (p, xs) ← withIsolatedMovePre (lowerMoveStmt s0)
          let all := p ++ xs
          pure (some (match all with | [one] => one | many => .block many))
      let c'? ← c?.mapM lowerMoveExpr
      let st'? ← match st? with
        | none => pure none
        | some stS =>
          let (p, xs) ← withIsolatedMovePre (lowerMoveStmt stS)
          let all := p ++ xs
          pure (some (match all with | [one] => one | many => .block many))
      let b' ← lowerMoveSingleBlock b
      modify fun s0 => { s0 with localTys := savedLocs }
      pure [.forStmt i'? c'? st'? b']
    | .switchStmt sc arms =>
      let sc' ← lowerMoveExpr sc
      let arms' ← arms.mapM fun a => do
        pure { a with body := ← lowerMoveStmtList a.body }
      pure [.switchStmt sc' arms']
    | .labelStmt l inner =>
      let ss ← lowerMoveStmtList [inner]
      match ss with
      | [] => pure [.labelStmt l .empty]
      | h :: tl => pure (.labelStmt l h :: tl)
    | .assumeStmt c => pure [.assumeStmt (← lowerMoveExpr c)]
    | .checkStmt c ln => pure [.checkStmt (← lowerMoveExpr c) ln]
    | .assertStmt c ln => pure [.assertStmt (← lowerMoveExpr c) ln]
    | .staticAssertStmt c msg => pure [.staticAssertStmt (← lowerMoveExpr c) msg]
    | other => pure [other]
end

/-- Lower parameters of a function/method: strips `.rvalRef` (`T &&` -> owned value `T`), and for
any owned RAII parameter `p` (with `ci.needsDtor`), binds `Cls p = p__in;` at the start of `body`
so Pass 4 (`insertRaiiDtors`) + `pruneMovedDtors` automatically manages `p`'s lifetime! -/
private def prepareOwnedParamsAndBody (sym : SymbolTable) (mt : MoveTable)
    (params : List ParamDecl) (body? : Option (List CppStmt))
    (enclosingClass? : Option String := none) :
    Except String (List ParamDecl × Option (List CppStmt)) := do
  let mut newParams : List ParamDecl := []
  let mut initLocs : Std.HashMap String QualType := {}
  let mut prolog : List CppStmt := []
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
        let inNm := s!"{pNm}__mvin"
        newParams := newParams ++ [{ p with ty := valTy, name := some inNm }]
        prolog := prolog ++ [.decl valTy pNm (.expr (.var inNm))]
      else
        newParams := newParams ++ [{ p with ty := valTy }]
    | _, _ =>
      newParams := newParams ++ [{ p with ty := valTy }]
  match body? with
  | none => pure (newParams, none)
  | some body =>
    let (body', _) ← (lowerMoveStmtList body).run
      { sym, mt, enclosingClass?, localTys := initLocs }
    pure (newParams, some (prolog ++ body'))

/-- Emit statements transferring fields from `srcExpr` into `this->dstField` inside a ctor. -/
private partial def emitMemberwiseToThisField (sym : SymbolTable) (thisField : String)
    (srcExpr : CppExpr) (clsCanon : String) (fuel : Nat := 16) : List CppStmt :=
  if fuel == 0 then []
  else match sym.classes.get? clsCanon with
    | none => [.assign (.arrow .thisExpr thisField) none srcExpr]
    | some ci =>
      let rec go (lv : CppLVal) (se : CppExpr) (cNm : String) (f : Nat) : List CppStmt :=
        if f == 0 then []
        else match sym.classes.get? cNm with
          | none => []
          | some subCi =>
            subCi.fields.flatMap fun fi =>
              let dFld := CppLVal.dot lv fi.name
              let sFld := CppExpr.field se fi.name
              match nonUnionClassOfQualType? sym fi.ty with
              | some s2 => go dFld sFld s2 (f - 1)
              | none => [CppStmt.assign dFld none sFld]
      let _ := ci
      go (.arrow .thisExpr thisField) srcExpr clsCanon fuel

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
      let (ps', body'?) ← prepareOwnedParamsAndBody sym0 mt fd.params fd.body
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
            -- Check if any member initializer moves a constructor parameter `: m_sub(std::move(p))`
            let mut remInits : List MemberInit := []
            let mut moveInitStmts : List CppStmt := []
            for mi in c.inits do
              match mi.args with
              | [.call [cm] _ [.stdMove (.var pNm)]] =>
                let subCls? := (ci?.bind fun ci =>
                  (ci.fields.find? (·.name == mi.fieldName)).bind fun fi =>
                    classNameOfQualType? sym0 fi.ty).orElse fun () =>
                  (findCtorByMangled sym0 cm).map (·.1)
                if let some subCls := subCls? then
                  moveInitStmts := moveInitStmts ++
                    emitMemberwiseToThisField sym0 mi.fieldName (.var pNm) subCls ++
                    emitZeroClassFields sym0 (.var pNm) subCls ++
                    [mkMarkDead pNm]
                else
                  remInits := remInits ++ [{ mi with args := [.var pNm] }]
              | [.stdMove (.var pNm)] =>
                remInits := remInits ++ [{ mi with args := [.var pNm] }]
                moveInitStmts := moveInitStmts ++ [mkMarkDead pNm]
              | _ =>
                remInits := remInits ++ [mi]
            let augBody := c.body.map fun b => moveInitStmts ++ b
            let (ps', body'?) ←
              prepareOwnedParamsAndBody sym0 mt c.params augBody (some cd.name)
            -- `prepareOwnedParamsAndBody` puts `p = p__mvin` prolog before `moveInitStmts`!
            pure (some { c with params := ps', inits := remInits, body := body'? })
        let meths' ← cd.methods.mapM fun m => do
          let enc? := if m.isStatic then none else some cd.name
          let (ps', body'?) ← prepareOwnedParamsAndBody sym0 mt m.params m.body enc?
          let ret' := stripRValRefType m.retTy
          pure { m with retTy := ret', params := ps', body := body'? }
        let dtor' ← cd.dtor.mapM fun dt => do
          let (_, body'?) ← prepareOwnedParamsAndBody sym0 mt [] dt.body (some cd.name)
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

private structure PruneDtorState where
  sym : SymbolTable
  needsAliveVar : Std.HashSet String := {}
  breakEnvs : List MoveEnv := []
  contEnvs : List MoveEnv := []
  inLabelEnvs : Std.HashMap String MoveEnv := {}
  outGotoEnvs : Std.HashMap String (List MoveEnv) := {}

private abbrev PruneM := StateM PruneDtorState

private def aliveFlagName (v : String) : String := s!"__cpp_alive_{v}"

mutual
  private partial def pruneDtorList (env : MoveEnv) (reach0 : Bool) (stmts : List CppStmt) :
      PruneM (List CppStmt × MoveEnv × Bool) := do
    let mut cur := env
    let mut reach := reach0
    let mut out : List CppStmt := []
    for s in stmts do
      let (s', next, ft) ← pruneDtorStmt cur reach s
      cur := next
      reach := ft
      match s' with
      | .empty => pure ()
      | _ => out := out ++ [s']
    pure (out, cur, reach)

  private partial def pruneDtorStmt (env : MoveEnv) (reach : Bool) (s : CppStmt) :
      PruneM (CppStmt × MoveEnv × Bool) := do
    let st ← get
    match s with
    | .decl ty nm _ =>
      let isRaii := !ty.isAnyRef && !(nm.endsWith "__mvin") &&
        (classNameOfQualType? st.sym ty).any fun cls =>
          (st.sym.classes.get? cls).any (·.needsDtor)
      let env' := if isRaii then env.insert nm .live else env
      pure (s, env', reach)
    | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) =>
      pure (s, if reach then env.insert nm .moved else env, reach)
    | .exprStmt (.stdCall "__cpp_mv_live" [] [.var nm]) =>
      pure (s, if reach then env.insert nm .live else env, reach)
    | .exprStmt (.stdCall "__cpp_cond_dtor" [] [.var nm, .var dm]) =>
      let dtorCall := CppStmt.exprStmt (.methodCall (.var nm) dm [])
      if !reach then return (.empty, env, false)
      match env.get? nm with
      | some .moved =>
        pure (.empty, env, true)
      | some .maybeMoved =>
        modify fun s0 => { s0 with needsAliveVar := s0.needsAliveVar.insert nm }
        pure (.ifStmt (.var (aliveFlagName nm)) (.block [dtorCall]) none, env, true)
      | _ =>
        pure (dtorCall, env, true)
    | .exprStmt (.methodCall (.var nm) dm []) =>
      if (findClassByDtorMangled st.sym dm).isSome then
        if !reach then return (.empty, env, false)
        match env.get? nm with
        | some .moved =>
          -- Statically moved-from local: SUPPRESS destructor completely!
          return (.empty, env, true)
        | some .maybeMoved =>
          -- Conditionally moved-from local: guard destructor with runtime alive flag!
          modify fun s0 => { s0 with needsAliveVar := s0.needsAliveVar.insert nm }
          let guarded := CppStmt.ifStmt (.var (aliveFlagName nm))
            (.block [.exprStmt (.methodCall (.var nm) dm [])]) none
          return (guarded, env, true)
        | _ =>
          return (s, env, true)
      pure (s, env, reach)
    | .block ss =>
      let (ss', envAfter, ft) ← pruneDtorList env reach ss
      pure (.block ss', restrictMoveEnv env envAfter, ft)
    | .ifStmt c t e? =>
      let (t', envT, ftT) ← pruneDtorStmt env reach t
      let (e'?, envE, ftE) ← match e? with
        | some e =>
          let (ep, ee, fe) ← pruneDtorStmt env reach e
          pure (some ep, ee, fe)
        | none => pure (none, env, reach)
      let outEnv := match ftT, ftE with
        | true, true => mergeMoveEnvs envT envE
        | true, false => envT
        | false, true => envE
        | false, false => env
      pure (.ifStmt c t' e'?, outEnv, ftT || ftE)
    | .whileStmt c b =>
      let savedBrk := st.breakEnvs
      let savedCnt := st.contEnvs
      let savedGotos := st.outGotoEnvs
      let savedAlive := st.needsAliveVar
      modify fun s0 => { s0 with breakEnvs := [], contEnvs := [] }
      let (_, envB1, ftB1) ← pruneDtorStmt env reach b
      let st1 ← get
      let backEnvs := (if ftB1 then [envB1] else []) ++ st1.contEnvs
      let headerEnv := match backEnvs with
        | [] => env
        | h :: tl =>
          if reach then mergeMoveEnvs env (restrictMoveEnv env (tl.foldl mergeMoveEnvs h))
          else restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let (b', _, _) ← pruneDtorStmt headerEnv reach b
      let st2 ← get
      let exitEnvs := (if reach then [headerEnv] else []) ++ st2.breakEnvs
      let outEnv := match exitEnvs with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.whileStmt c b', outEnv, !exitEnvs.isEmpty)
    | .doWhileStmt b c =>
      let savedBrk := st.breakEnvs
      let savedCnt := st.contEnvs
      let savedGotos := st.outGotoEnvs
      let savedAlive := st.needsAliveVar
      modify fun s0 => { s0 with breakEnvs := [], contEnvs := [] }
      let (_, envB1, ftB1) ← pruneDtorStmt env reach b
      let st1 ← get
      let backEnvs := (if ftB1 then [envB1] else []) ++ st1.contEnvs
      let headerEnv := match backEnvs with
        | [] => env
        | h :: tl =>
          if reach then mergeMoveEnvs env (restrictMoveEnv env (tl.foldl mergeMoveEnvs h))
          else restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let (b', envB2, ftB2) ← pruneDtorStmt headerEnv reach b
      let st2 ← get
      let exitEnvs := (if ftB2 then [envB2] else []) ++ st2.contEnvs ++ st2.breakEnvs
      let outEnv := match exitEnvs with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.doWhileStmt b' c, outEnv, !exitEnvs.isEmpty)
    | .forStmt i? c? st? b =>
      let (i'?, envInit, ftI) ← match i? with
        | none => pure (none, env, reach)
        | some (.block ss) =>
          let (ss', ei, fi) ← pruneDtorList env reach ss
          pure (some (.block ss'), ei, fi)
        | some i =>
          let (ip, ei, fi) ← pruneDtorStmt env reach i
          pure (some ip, ei, fi)
      let stPre ← get
      let savedBrk := stPre.breakEnvs
      let savedCnt := stPre.contEnvs
      let savedGotos := stPre.outGotoEnvs
      let savedAlive := stPre.needsAliveVar
      modify fun s0 => { s0 with breakEnvs := [], contEnvs := [] }
      let (_, envB1, ftB1) ← pruneDtorStmt envInit ftI b
      let st1 ← get
      let preStep1 := (if ftB1 then [envB1] else []) ++ st1.contEnvs
      let back1 ← match preStep1, st? with
        | [], _ => pure envInit
        | h :: tl, some stS =>
          let (_, es, _) ← pruneDtorStmt (tl.foldl mergeMoveEnvs h) true stS
          pure es
        | h :: tl, none => pure (tl.foldl mergeMoveEnvs h)
      let headerEnv :=
        if ftI then mergeMoveEnvs envInit (restrictMoveEnv envInit back1) else envInit
      modify fun s0 => {
        s0 with
        breakEnvs := [], contEnvs := [], outGotoEnvs := savedGotos, needsAliveVar := savedAlive
      }
      let (b', envB2, ftB2) ← pruneDtorStmt headerEnv ftI b
      let st2 ← get
      let st'? ← match st? with
        | none => pure none
        | some stS =>
          let preStep2 := (if ftB2 then [envB2] else []) ++ st2.contEnvs
          let (stepEnv, stepReach) := match preStep2 with
            | [] => (headerEnv, false)
            | h :: tl => (tl.foldl mergeMoveEnvs h, true)
          let (stp, _, _) ← pruneDtorStmt stepEnv stepReach stS
          pure (some stp)
      let exitEnvs := (if ftI && c?.isSome then [headerEnv] else []) ++ st2.breakEnvs
      let outEnv := match exitEnvs with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      modify fun s0 => { s0 with breakEnvs := savedBrk, contEnvs := savedCnt }
      pure (.forStmt i'? c? st'? b', outEnv, !exitEnvs.isEmpty)
    | .switchStmt sc arms =>
      let savedBrk := st.breakEnvs
      let mut brkExits : List MoveEnv := []
      let mut fallEnv? : Option MoveEnv := none
      let mut arms' : List CppSwitchArm := []
      for arm in arms do
        let hasDirect := reach && (!arm.vals.isEmpty || arm.hasDefault)
        let (armEnv, armReach) := match hasDirect, fallEnv? with
          | true, some fe => (mergeMoveEnvs env fe, true)
          | true, none => (env, true)
          | false, some fe => (fe, true)
          | false, none => (env, false)
        modify fun s0 => { s0 with breakEnvs := [] }
        let (b', envA, ftA) ← pruneDtorList armEnv armReach arm.body
        let stA ← get
        brkExits := brkExits ++ stA.breakEnvs
        fallEnv? := if ftA then some (restrictMoveEnv env envA) else none
        arms' := arms' ++ [{ arm with body := b' }]
      modify fun s0 => { s0 with breakEnvs := savedBrk }
      let armExits : List MoveEnv :=
        (if reach && !(arms.any (·.hasDefault)) then [env] else []) ++
        brkExits ++ fallEnv?.toList
      let outEnv := match armExits with
        | [] => env
        | h :: tl => restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
      pure (.switchStmt sc arms', outEnv, !armExits.isEmpty)
    | .breakStmt =>
      if reach then
        modify fun s0 => { s0 with breakEnvs := env :: s0.breakEnvs }
      pure (.breakStmt, env, false)
    | .continueStmt =>
      if reach then
        modify fun s0 => { s0 with contEnvs := env :: s0.contEnvs }
      pure (.continueStmt, env, false)
    | .retStmt _ =>
      pure (s, env, false)
    | .gotoStmt lbl =>
      if reach then
        modify fun s0 => { s0 with outGotoEnvs := pushGotoLabelEnv s0.outGotoEnvs lbl env }
      pure (s, env, false)
    | .labelStmt l inner =>
      let incoming : List MoveEnv :=
        (if reach then [env] else []) ++ (st.inLabelEnvs.get? l).toList
      match incoming with
      | [] =>
        let (inner', env', ft) ← pruneDtorStmt env false inner
        pure (.labelStmt l inner', env', ft)
      | h :: tl =>
        let lblEnv := restrictMoveEnv env (tl.foldl mergeMoveEnvs h)
        let (inner', env', ft) ← pruneDtorStmt lblEnv true inner
        pure (.labelStmt l inner', env', ft)
    | other =>
      pure (other, env, reach)
end

/-- Materialize `bool __cpp_alive_<v>` ONLY for conditionally moved locals in `needsAlive`,
and erase all `__cpp_mv_dead` / `__cpp_mv_live` markers otherwise. -/
private partial def finalizeAliveMarkers (needsAlive : Std.HashSet String)
    (stmts : List CppStmt) : List CppStmt :=
  stmts.flatMap finalizeOne
where
  finalizeSingle (s : CppStmt) : CppStmt :=
    match finalizeOne s with
    | [] => .empty
    | [one] => one
    | many => .block many

  finalizeOne (s : CppStmt) : List CppStmt :=
    match s with
    | .decl _ nm _ =>
      if needsAlive.contains nm then
        [s,
         .decl (QualType.plain .bool) (aliveFlagName nm) (.expr (.boolLit true))]
      else [s]
    | .exprStmt (.stdCall "__cpp_mv_dead" [] [.var nm]) =>
      if needsAlive.contains nm then
        [.assign (.var (aliveFlagName nm)) none (.boolLit false)]
      else []
    | .exprStmt (.stdCall "__cpp_mv_live" [] [.var nm]) =>
      if needsAlive.contains nm then
        [.assign (.var (aliveFlagName nm)) none (.boolLit true)]
      else []
    | .block ss => [.block (finalizeAliveMarkers needsAlive ss)]
    | .ifStmt c t e? =>
      [.ifStmt c (finalizeSingle t) (e?.map finalizeSingle)]
    | .whileStmt c b =>
      [.whileStmt c (finalizeSingle b)]
    | .doWhileStmt b c =>
      [.doWhileStmt (finalizeSingle b) c]
    | .forStmt i? c? st? b =>
      [.forStmt (i?.map finalizeSingle) c? (st?.map finalizeSingle) (finalizeSingle b)]
    | .switchStmt sc arms =>
      [.switchStmt sc (arms.map fun a => { a with body := finalizeAliveMarkers needsAlive a.body })]
    | .labelStmt l inner =>
      match finalizeOne inner with
      | [] => [.labelStmt l .empty]
      | h :: tl => .labelStmt l h :: tl
    | other => [other]

private def pruneBodyDtors (sym : SymbolTable) (params : List ParamDecl)
    (body : List CppStmt) : List CppStmt := Id.run do
  let initEnv : MoveEnv := params.foldl (fun m p =>
    match p.name with
    | some pnm =>
      let isRaii := !p.ty.isAnyRef && !(pnm.endsWith "__mvin") &&
        (classNameOfQualType? sym p.ty).any fun cls =>
          (sym.classes.get? cls).any (·.needsDtor)
      if isRaii then m.insert pnm .live else m
    | none => m) {}
  let mut curLblEnvs : Std.HashMap String MoveEnv := {}
  if body.any stmtHasAnyGotoInMove then
    let nLbls := body.foldl (fun n s => n + countLabelsInMoveStmt s) 0
    let maxRounds := nLbls * 6 + 4
    for _ in [:maxRounds] do
      let (_, stIter) := (pruneDtorList initEnv true body).run
        { sym, inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
      let nextLblEnvs := collapseGotoLabelEnvs curLblEnvs stIter.outGotoEnvs
      if labelEnvMapEq curLblEnvs nextLblEnvs then break
      curLblEnvs := nextLblEnvs
  let ((body1, _, _), st) := (pruneDtorList initEnv true body).run
    { sym, inLabelEnvs := curLblEnvs, outGotoEnvs := {} }
  let paramAliveDecls : List CppStmt := params.filterMap fun p =>
    match p.name with
    | some pnm =>
      if !(pnm.endsWith "__mvin") && st.needsAliveVar.contains pnm then
        some (.decl (QualType.plain .bool) (aliveFlagName pnm) (.expr (.boolLit true)))
      else none
    | none => none
  return paramAliveDecls ++ finalizeAliveMarkers st.needsAliveVar body1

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
