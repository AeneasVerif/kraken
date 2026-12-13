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
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Per-Method `.text` `CallTable` & Forwarding VThunk Synthesis (`Obj.VTable`)

Pure (non-`meta`) vtable planner and thunk synthesizer for Tier-2 C++0 polymorphic hierarchies:
* Enforces the x86-64 6-GPR argument ceiling on every virtual method (`1` for implicit `this` +
  lowered parameter GPRs `≤ 6`), emitting an actionable diagnostic pointing to the caller-owned
  parameter-block struct pattern when exceeded.
* Registers per-virtual-method `CallTable` signatures (`<Root>__vtbl__<slot>`) and virtual
  destructor tables (`<Root>__vtbl__dtor`) in `SymbolTable` (preserving `const` on `this` for
  `const` virtual methods).
* Synthesizes ABI-uniform forwarding vthunks `<Sub>__<k>__<slot>__vthunk` and `<Sub>__vdtor`,
  where `k` is the slot's vtable index (unique per `Sub`, since derived classes extend the
  inherited slot list):
  - Emits statement call + `return;` for `void` virtual methods (never `return void_call(...)`).
  - Emits non-`static inline` linkage (`isStatic := false, isInline := false`) so
    `pruneInline := true` accepts all `call_table` targets while still allowing concrete
    `static inline` implementations to inline into their vthunks.
  - Resolves inherited non-pure default virtual base bodies for optional callbacks.
  - Handles covariant pointer/reference return upcasts at 0-byte pointer offset.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Unlowered `CallTable` specification emitted by `registerVirtualTables` or `resolveFnRefTables`
and lowered to `C0.CallTableDecl` after `StdTypes` + `ConstRef` signature flattening. -/
public structure PendingVTable : Type where
  name : String
  thisParam? : Option ParamDecl := none
  params : List ParamDecl
  retTy : QualType
  targets : List String
  deriving Inhabited

private def paramTypesEqVT (a b : List ParamDecl) : Bool :=
  a.length == b.length && (a.zip b).all fun (pa, pb) => pa.ty == pb.ty

/-- Count how many GPR argument registers `qt` occupies after `StdTypes` + `ConstRef` lowering. -/
private def countParamGprSlots (sym : SymbolTable) (qt : QualType) : Except String Nat := do
  if isStdSroaQualTy qt then
    let comps ← sroaComponents sym qt
    pure ((comps.filter fun c => c.ty != .f64).length)
  else if let some (_, sFlat) := sroaFieldsOfValueQual? sym qt then
    pure ((sFlat.filter fun (_, c) => c.ty != .f64).length)
  else if qt.ty == .f64 then
    pure 0
  else
    pure 1

/-- Validate that a virtual method's lowered ABI signature (`this` + explicit parameters) fits
within the 6-GPR x86-64 register argument ceiling. -/
private def checkVirtualMethodGprLimit (sym : SymbolTable) (introCls : String)
    (sl : VirtualSlotSpec) : Except String Unit := do
  let mut gprTotal : Nat := 1 -- implicit `this` pointer in `%rdi` / `x0`
  for p in sl.params do
    gprTotal := gprTotal + (← countParamGprSlots sym p.ty)
  if gprTotal > 6 then
    throw (s!"virtual method '{introCls}::{sl.methodName}' requires {gprTotal} GPR arguments " ++
      "(including implicit 'this'), exceeding the x86-64 6-register ABI ceiling; " ++
      "pack excess arguments into a caller-owned parameter-block struct pointer")

/-- Find the most-derived concrete overrider `(implClass, MethodInfo)` of virtual slot `sl`
for concrete subclass `subCanon` (falling back to inherited non-pure default virtual bodies). -/
def findFinalOverrider (sym : SymbolTable) (subCanon : String) (sl : VirtualSlotSpec) :
    Except String (String × MethodInfo) := do
  let some subCi := sym.classes.get? subCanon
    | throw s!"unknown concrete subclass '{subCanon}' during vtable synthesis"
  for anc in subCanon :: subCi.ancestors do
    if let some ancCi := sym.classes.get? anc then
      let cands := ancCi.methods.getD sl.methodName []
      if let some mi := cands.find? (fun m =>
          !m.isStatic && m.isConst == sl.isConst && paramTypesEqVT m.params sl.params) then
        if mi.isPureVirtual || !mi.hasBody then
          throw (s!"concrete class '{subCanon}' has unimplemented pure virtual method " ++
            s!"'{anc}::{sl.methodName}'")
        return (anc, mi)
  throw (s!"no implementation found for virtual method '{sl.introClass}::{sl.methodName}' " ++
    s!"in concrete class '{subCanon}'")

/-- Forwarding vthunk name for vtable slot index `k` (with key `slotKey`) of concrete class `sub`.
The slot index keeps names unique when a derived class introduces a new virtual method with the
same name (and hence the same `slotKey`) as an inherited one. -/
private def vthunkName (sub : String) (k : Nat) (slotKey : String) : String :=
  s!"{sub}__{k}__{slotKey}__vthunk"

private def mkNamedSlotParams (ps : List ParamDecl) : List ParamDecl :=
  ((List.range ps.length).zip ps).map fun (k, p) =>
    { p with name := some s!"__vp_{k}", defaultVal := none }

/-- Pass 1b virtual-table registration: validates 6-GPR ABI arity limits on all virtual methods,
builds `PendingVTable` descriptors, and registers `mkCallTableCallee` entries in `sym.fnByMangled`
so `StdTypes` and `ConstRef` lower indirect virtual calls identically to direct calls. -/
public def registerVirtualTables (plan : HierarchyPlan) (sym0 : SymbolTable) :
    Except String (SymbolTable × List PendingVTable) := do
  let mut sym := sym0
  let mut vtables : List PendingVTable := []
  let idxParam : ParamDecl := { ty := QualType.plain CppType.u32, name := some "__vidx" }
  for clsNm in plan.topoClasses do
    let some ci := sym.classes.get? clsNm | continue
    -- 1. Root virtual destructor table `<Root>__vtbl__dtor`
    if ci.polyRoot == some clsNm && ci.hasVirtualDtor then
      let vdtorTbl := s!"{clsNm}__vtbl__dtor"
      let subs := plan.concreteSubs.getD clsNm []
      let targets := subs.map fun sub => s!"{sub}__vdtor"
      let thisParam : ParamDecl := {
        ty := QualType.plain (.ptr (QualType.plain (.structTag [clsNm] false)))
        name := some "__this"
      }
      let voidRet := QualType.plain .void
      let calleeNm := mkCallTableCallee vdtorTbl
      let fi : FnInfo := {
        mangledName := calleeNm, stem := calleeNm, nsPath := ci.nsPath, rawName := vdtorTbl
        retTy := voidRet, params := [idxParam, thisParam], hasDef := true
      }
      sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm fi }
      vtables := vtables ++ [{
        name := vdtorTbl, thisParam? := some thisParam, params := [], retTy := voidRet, targets
      }]
    -- 2. Per-method virtual tables `<Intro>__vtbl__<slotKey>` introduced on `clsNm`
    for (sl, k) in (plan.slotsByClass.getD clsNm []).zipIdx do
      if sl.introClass == clsNm then
        checkVirtualMethodGprLimit sym clsNm sl
        let subs := plan.concreteSubs.getD clsNm []
        let targets := subs.map fun sub => vthunkName sub k sl.slotKey
        let thisParam : ParamDecl := {
          ty := QualType.plain (.ptr { ty := .structTag [clsNm] false, isConst := sl.isConst })
          name := some "__this"
        }
        let namedParams := mkNamedSlotParams sl.params
        let calleeNm := mkCallTableCallee sl.vtableName
        let fi : FnInfo := {
          mangledName := calleeNm, stem := calleeNm, nsPath := ci.nsPath, rawName := sl.vtableName
          retTy := sl.retTy, params := idxParam :: thisParam :: namedParams, hasDef := true
        }
        sym := { sym with fnByMangled := sym.fnByMangled.insert calleeNm fi }
        vtables := vtables ++ [{
          name := sl.vtableName, thisParam? := some thisParam, params := namedParams
          retTy := sl.retTy, targets
        }]
  pure (sym, vtables)

/-- Pass 5a post-pass: synthesize non-`static inline` forwarding vthunks
`<Sub>__<k>__<slot>__vthunk` and virtual destructor entries `<Sub>__vdtor` into `unit` and
`sym.fnByMangled`. -/
public def emitVThunks (plan : HierarchyPlan) (sym0 : SymbolTable) (unit : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  let mut sym := sym0
  let mut thunks : List CppDecl := []
  for clsNm in plan.topoClasses do
    let some ci := sym.classes.get? clsNm | continue
    -- 1. Virtual destructor thunks `<Sub>__vdtor`
    if ci.polyRoot == some clsNm && ci.hasVirtualDtor then
      let thisParam : ParamDecl := {
        ty := QualType.plain (.ptr (QualType.plain (.structTag [clsNm] false)))
        name := some "__this"
      }
      let voidRet := QualType.plain .void
      for sub in plan.concreteSubs.getD clsNm [] do
        let vdtorNm := s!"{sub}__vdtor"
        let subPtrTy := QualType.plain (.ptr (QualType.plain (.structTag [sub] false)))
        let castThis : CppExpr :=
          if sub == clsNm then .var "__this" else .cast subPtrTy (.var "__this")
        let body : List CppStmt := [
          .callStmt [] [s!"{sub}__dtor__mem"] true [castThis],
          .retStmt []
        ]
        let fd : FnDecl := {
          name := vdtorNm, isStatic := false, isInline := false
          retTy := voidRet, params := [thisParam], body := some body
        }
        let fi : FnInfo := {
          mangledName := vdtorNm, stem := vdtorNm, nsPath := ci.nsPath, rawName := vdtorNm
          retTy := voidRet, params := [thisParam]
          isStatic := false, isInline := false, hasDef := true
        }
        sym := { sym with fnByMangled := sym.fnByMangled.insert vdtorNm fi }
        thunks := thunks ++ [.fnDecl fd]
    -- 2. Virtual method forwarding vthunks `<Sub>__<k>__<slotKey>__vthunk`
    for (sl, k) in (plan.slotsByClass.getD clsNm []).zipIdx do
      if sl.introClass == clsNm then
        let thisParam : ParamDecl := {
          ty := QualType.plain (.ptr { ty := .structTag [clsNm] false, isConst := sl.isConst })
          name := some "__this"
        }
        let namedParams := mkNamedSlotParams sl.params
        let paramVars := (List.range sl.params.length).map fun k => CppExpr.var s!"__vp_{k}"
        for sub in plan.concreteSubs.getD clsNm [] do
          let (implCls, implMi) ← findFinalOverrider sym sub sl
          let vthunkNm := vthunkName sub k sl.slotKey
          let implPtrTy :=
            QualType.plain (.ptr { ty := .structTag [implCls] false, isConst := sl.isConst })
          let castThis : CppExpr :=
            if implCls == clsNm then .var "__this" else .cast implPtrTy (.var "__this")
          let callArgs := castThis :: paramVars
          -- `void` virtual vthunks emit statement call + `return;` (NEVER `return f(...);`)!
          let body : List CppStmt :=
            if sl.retTy.ty == .void then
              [.callStmt [] [implMi.mangledName] true callArgs, .retStmt []]
            else
              let rawCall := CppExpr.call [implMi.mangledName] true callArgs
              let retExpr :=
                if implMi.retTy != sl.retTy && !sl.retTy.isRef then
                  .cast sl.retTy rawCall
                else
                  rawCall
              [.retStmt [retExpr]]
          let allParams := thisParam :: namedParams
          let fd : FnDecl := {
            name := vthunkNm, isStatic := false, isInline := false
            retTy := sl.retTy, params := allParams, body := some body
          }
          let fi : FnInfo := {
            mangledName := vthunkNm, stem := vthunkNm, nsPath := ci.nsPath, rawName := vthunkNm
            retTy := sl.retTy, params := allParams
            isStatic := false, isInline := false, hasDef := true
          }
          sym := { sym with fnByMangled := sym.fnByMangled.insert vthunkNm fi }
          thunks := thunks ++ [.fnDecl fd]
  pure ({ decls := unit.decls ++ thunks }, sym)

end LeanQbe.T.Frontend.C0.Cpp
