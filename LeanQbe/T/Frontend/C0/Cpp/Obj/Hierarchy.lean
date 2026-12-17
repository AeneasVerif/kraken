/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.StdTypes
public import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
# C++0 Single-Inheritance Hierarchy, `u32 __vtag` & Override Validation (`Obj.Hierarchy`)

Pure (non-`meta`) Pass 1a planner for Tier-2 C++0 object hierarchies:
* Strictly enforces tree single `public` non-`virtual` inheritance (`≤ 1` base specifier; rejects
  multiple bases, `private`/`protected`/`virtual` bases, `union` inheritance, `final` bases,
  incomplete bases, and inheritance cycles fail-closed).
* Partitions polymorphic classes into disjoint root trees, assigns deterministic DFS-preorder
  `u32 __vtag` tags (`0 .. K-1`) to concrete classes, and computes `[vtagLo, vtagLo + vtagCount)`
  subtree intervals for $O(1)$ range-checked `cpp0::dyn_cast<Sub>`.
* Validates `virtual`, `override`, `final`, pure virtual `= 0`, virtual destructors, covariant
  pointer/reference returns (at 0-byte `this` offset), and abstract-class classification.
* Transforms struct layouts in topological root-to-leaf order (`u32 __vtag` @ offset 0 on
  polymorphic roots; `struct Base __base` @ offset 0 on derived classes) and forces `.memOnly`
  storage on all polymorphic classes (eliminating object slicing by construction).
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Resolved virtual method slot tracked down a polymorphic single-inheritance tree. -/
public structure VirtualSlotSpec : Type where
  introClass : String
  slotKey : String
  vtableName : String
  methodName : String
  retTy : QualType
  params : List ParamDecl
  isConst : Bool
  curImplClass : String
  curDecl : MethodDecl
  deriving Inhabited

/-- Hierarchy plan associating every polymorphic class with its active virtual slots and
concrete DFS-preorder subclass list. -/
public structure HierarchyPlan : Type where
  slotsByClass : Std.HashMap String (List VirtualSlotSpec) := {}
  concreteSubs : Std.HashMap String (List String) := {}
  topoClasses : List String := []
  deriving Inhabited

/-- Canonical equality on `QualType` via `canonTypeEq`, optionally ignoring top-level value
`const` while preserving inner pointer/reference/span pointee `const`. -/
public def qualTypeCanonEq (sym : SymbolTable) (ignoreTopConst : Bool) (a b : QualType) : Bool :=
  (ignoreTopConst || a.isConst == b.isConst) && canonTypeEq sym a.ty b.ty

/-- True iff top-level `const` on a return type `qt` is semantically significant (class/struct/
union/aggregate/template value types, as opposed to non-class scalar/pointer/enum prvalues). -/
private def retTopConstMatters (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.ty with
  | .structTag _ _ | .unionTag _ _ | .anonAggregate _ _
  | .optional _ | .expected _ _ | .span _ | .tuple _
  | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ => true
  | .named [nm] false => sym.classes.contains nm
  | _ => false

/-- Canonical return-type equality (`[class.virtual]/8`): uses `canonTypeEq`, checks reference
kind, and preserves top-level `const` equality on by-value class/aggregate return types. -/
public def retTypeCanonEq (sym : SymbolTable) (a b : QualType) : Bool :=
  canonTypeEq sym a.ty b.ty && a.isRef == b.isRef &&
    (!retTopConstMatters sym a || a.isConst == b.isConst)

/-- Equality on parameter lists via `canonTypeEq`, optionally stripping top-level value `const`. -/
public def paramTypesEqCore (ignoreTopConst : Bool) (a b : List ParamDecl)
    (sym : SymbolTable := {}) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) => qualTypeCanonEq sym ignoreTopConst pa.ty pb.ty

/-- Effective `ScopeUsings` inside class `ci` (enclosing namespace usings + class type aliases). -/
public def clsScopeUsings (sym : SymbolTable) (ci : ClassInfo) : ScopeUsings :=
  (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }

/-- Resolve parameter types of a class member in class scope, rejecting `auto` parameters. -/
def resolveParamListInCls (sym : SymbolTable) (ci : ClassInfo) (desc : String)
    (ps : List ParamDecl) : Except String (List ParamDecl) := do
  let us := clsScopeUsings sym ci
  ps.mapM fun p => do
    let rty ← resolveTypeInScope sym ci.nsPath us p.ty
    if rty.hasAuto then
      throw s!"C++0 does not allow 'auto' in parameter type of '{desc}'"
    pure { p with ty := rty }

private def resolveInClassSigsH (sym : SymbolTable) (cd : ClassDecl)
    (clsErrCtx : String := "in hierarchy resolution") : Except String ClassDecl := do
  let some ci := sym.classes.get? cd.name
    | throw s!"unknown class '{cd.name}' {clsErrCtx}"
  let us := clsScopeUsings sym ci
  let methods' ← cd.methods.mapM fun m => do
    let rret ← resolveTypeInScope sym ci.nsPath us m.retTy
    if rret.hasAuto then
      throw s!"C++0 does not allow 'auto' in return type of '{cd.name}::{m.name}'"
    let rps ← resolveParamListInCls sym ci s!"{cd.name}::{m.name}" m.params
    pure { m with retTy := rret, params := rps }
  let ctors' ← cd.ctors.mapM fun c => do
    let rps ← resolveParamListInCls sym ci s!"{cd.name}::{cd.name}" c.params
    pure { c with params := rps }
  pure { cd with methods := methods', ctors := ctors' }

private def mergeMemberInlineAttr (desc : String) (a b : CppInlineAttr) :
    Except String CppInlineAttr :=
  if a == .auto then pure b
  else if b == .auto then pure a
  else if a == b then pure a
  else throw s!"conflicting inline attributes on {desc}"

/-- Merge out-of-line `Cls::m`, `Cls::Cls`, and `Cls::~Cls` definitions into `ClassDecl`s
so `Hierarchy`/`VTable` and `ClassRaii` see complete method/destructor bodies. -/
public def mergeOutOfLineIntoClasses (sym : SymbolTable) (unit : CppUnit)
    (ignoreTopParamConst : Bool := true) (rejectPureVirtual : Bool := true)
    (clsErrCtx : String := "in hierarchy resolution") : Except String CppUnit := do
  let mut clsMap : Std.HashMap String ClassDecl := {}
  for d in unit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        let cd' ← resolveInClassSigsH sym cd clsErrCtx
        clsMap := clsMap.insert cd.name cd'
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if let some [clsCanon] := fd.qualClass then
        let some cd := clsMap.get? clsCanon
          | throw s!"unknown class '{clsCanon}' in out-of-line method '{fd.name}'"
        let idx? := cd.methods.findIdx? fun m =>
          m.name == fd.name && m.isConst == fd.isConstMethod &&
            paramTypesEqCore ignoreTopParamConst m.params fd.params sym
        let some idx := idx?
          | throw (s!"out-of-line method '{clsCanon}::{fd.name}' does not match any " ++
              s!"declaration in class '{clsCanon}' (check signature and 'const' qualifier)")
        let orig := cd.methods[idx]!
        if rejectPureVirtual && orig.isPureVirtual then
          throw s!"pure virtual method '{clsCanon}::{fd.name}' ('= 0') cannot be defined"
        if orig.body.isSome && fd.body.isSome then
          throw s!"duplicate definition of method '{clsCanon}::{fd.name}'"
        if !retTypeCanonEq sym orig.retTy fd.retTy then
          throw (s!"out-of-line method '{clsCanon}::{fd.name}' return type " ++
            "does not match declaration")
        let mergedParams := (orig.params.zip fd.params).map fun (op, fp) => {
          op with
          ty := { op.ty with isConst := fp.ty.isConst }
          name := fp.name.orElse (fun () => op.name)
          defaultVal := op.defaultVal.orElse (fun () => fp.defaultVal)
        }
        let inlineAttr ← mergeMemberInlineAttr s!"method '{clsCanon}::{fd.name}'"
          orig.inlineAttr fd.inlineAttr
        let mergedM : MethodDecl := {
          orig with
          params := mergedParams
          body := fd.body.orElse (fun () => orig.body)
          isInline := orig.isInline || fd.isInline
          inlineAttr
          pragmas := orig.pragmas ++ fd.pragmas
        }
        clsMap := clsMap.insert clsCanon { cd with methods := cd.methods.set idx mergedM }
    | .outOfLineCtor [clsCanon] ctor =>
      let some cd := clsMap.get? clsCanon
        | throw s!"unknown class '{clsCanon}' in out-of-line constructor"
      let idx? := cd.ctors.findIdx? fun c =>
        paramTypesEqCore ignoreTopParamConst c.params ctor.params sym
      let some idx := idx?
        | throw s!"out-of-line constructor '{clsCanon}::{clsCanon}' matches no in-class declaration"
      let orig := cd.ctors[idx]!
      if orig.isDeleted then
        throw s!"cannot define deleted constructor of '{clsCanon}'"
      if orig.body.isSome && ctor.body.isSome then
        throw s!"duplicate definition of constructor '{clsCanon}::{clsCanon}'"
      let mergedParams := (orig.params.zip ctor.params).map fun (op, fp) => {
        op with
        ty := { op.ty with isConst := fp.ty.isConst }
        name := fp.name.orElse (fun () => op.name)
        defaultVal := op.defaultVal.orElse (fun () => fp.defaultVal)
      }
      let inlineAttr ← mergeMemberInlineAttr s!"constructor '{clsCanon}::{clsCanon}'"
        orig.inlineAttr ctor.inlineAttr
      let mergedC : CtorDecl := {
        orig with
        params := mergedParams, inits := ctor.inits
        body := ctor.body.orElse (fun () => orig.body)
        isInline := orig.isInline || ctor.isInline
        inlineAttr
      }
      clsMap := clsMap.insert clsCanon { cd with ctors := cd.ctors.set idx mergedC }
    | .outOfLineDtor [clsCanon] dtor =>
      let some cd := clsMap.get? clsCanon
        | throw s!"unknown class '{clsCanon}' in out-of-line destructor"
      let some orig := cd.dtor
        | throw s!"out-of-line destructor '{clsCanon}::~{clsCanon}' has no in-class declaration"
      if orig.body.isSome && dtor.body.isSome then
        throw s!"duplicate definition of destructor '{clsCanon}::~{clsCanon}'"
      let inlineAttr ← mergeMemberInlineAttr s!"destructor '{clsCanon}::~{clsCanon}'"
        orig.inlineAttr dtor.inlineAttr
      let mergedD : DtorDecl := {
        orig with
        body := dtor.body.orElse (fun () => orig.body)
        isInline := orig.isInline || dtor.isInline
        inlineAttr
      }
      clsMap := clsMap.insert clsCanon { cd with dtor := some mergedD }
    | _ => pure ()
  let mut out : List CppDecl := []
  for d in unit.decls do
    match d with
    | .classDecl cd =>
      if cd.isForwardDecl then out := out ++ [d]
      else out := out ++ [.classDecl (clsMap.getD cd.name cd)]
    | .fnDecl fd =>
      if fd.qualClass.isNone then out := out ++ [d]
    | .outOfLineCtor _ _ | .outOfLineDtor _ _ => pure ()
    | other => out := out ++ [other]
  pure { decls := out }

private def classNameOfTypeH? (sym : SymbolTable) : CppType → Option String
  | .structTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => if ci.isUnion then none else some nm
    | none => none
  | _ => none

/-- Validate exact or covariant pointer/reference override return types (`Derived*` / `Derived&`
overriding `Base*` / `Base&` at 0-byte pointer offset). -/
private def checkOverrideReturnCompat (sym : SymbolTable) (clsName methName : String)
    (subRet baseRet : QualType) : Except String Unit := do
  if retTypeCanonEq sym subRet baseRet then return ()
  match subRet.ty, baseRet.ty with
  | .ptr subIn, .ptr baseIn =>
    if subRet.isConst != baseRet.isConst then
      pure ()
    checkPtrConstCompat subIn baseIn s!"covariant return on '{clsName}::{methName}'"
    match classNameOfTypeH? sym subIn.ty, classNameOfTypeH? sym baseIn.ty with
    | some sc, some bc =>
      if isDerivedFrom sym sc bc then return ()
    | _, _ => pure ()
  | .ref subIn, .ref baseIn =>
    if !(subIn.isConst && !baseIn.isConst) then
      match classNameOfTypeH? sym subIn.ty, classNameOfTypeH? sym baseIn.ty with
      | some sc, some bc =>
        if isDerivedFrom sym sc bc then return ()
      | _, _ => pure ()
  | _, _ => pure ()
  throw (s!"virtual override '{clsName}::{methName}' has return type incompatible with " ++
    "overridden base virtual method")

private def computeSlotKey (sym : SymbolTable) (introMethods : List MethodDecl)
    (m : MethodDecl) : String :=
  let virtSame := introMethods.filter fun other =>
    (other.isVirtual || other.isOverride || other.isFinal || other.isPureVirtual) &&
    other.name == m.name
  if virtSame.length ≤ 1 then m.name
  else
    let baseKey := mangleFnName m.name (m.params.map (·.ty)) true false
    let hasConstTwin := virtSame.any fun other =>
      other.isConst != m.isConst && paramTypesEqCore true other.params m.params sym
    if hasConstTwin && m.isConst then s!"{baseKey}__c" else baseKey

private def classDeclaresVirtual (cd : ClassDecl) : Bool :=
  cd.methods.any (fun m => m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual) ||
  (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal || d.isPureVirtual)
    |>.getD false)

private partial def dfsAssignVtags (childrenMap : Std.HashMap String (List String))
    (isAbsMap : Std.HashMap String Bool) (cur : String) (nextTag : Nat)
    (vtags : Std.HashMap String (Option Nat))
    (ranges : Std.HashMap String (Nat × Nat))
    (subsMap : Std.HashMap String (List String)) :
    Nat × Std.HashMap String (Option Nat) × Std.HashMap String (Nat × Nat) ×
      Std.HashMap String (List String) := Id.run do
  let lo := nextTag
  let isAbs := isAbsMap.getD cur false
  let mut tagNow := nextTag
  let mut vtagsCur := vtags
  let mut myConcretes : List String := []
  if isAbs then
    vtagsCur := vtagsCur.insert cur none
  else
    vtagsCur := vtagsCur.insert cur (some tagNow)
    myConcretes := [cur]
    tagNow := tagNow + 1
  let mut rangesCur := ranges
  let mut subsCur := subsMap
  for ch in childrenMap.getD cur [] do
    let (tNext, vt', rg', sb') :=
      dfsAssignVtags childrenMap isAbsMap ch tagNow vtagsCur rangesCur subsCur
    tagNow := tNext
    vtagsCur := vt'
    rangesCur := rg'
    subsCur := sb'
    myConcretes := myConcretes ++ (sb'.getD ch [])
  rangesCur := rangesCur.insert cur (lo, tagNow - lo)
  subsCur := subsCur.insert cur myConcretes
  return (tagNow, vtagsCur, rangesCur, subsCur)

/-- Build and validate all single-inheritance trees, DFS-preorder `__vtag` assignments, virtual
method slots, and SysV LP64 prefix-embedded struct layouts. -/
public def buildClassHierarchies (unit0 : CppUnit) (sym0 : SymbolTable) :
    Except String (CppUnit × SymbolTable × HierarchyPlan) := do
  let unit ← mergeOutOfLineIntoClasses sym0 unit0
  let mut clsOrder : List String := []
  let mut clsDecls : Std.HashMap String ClassDecl := {}
  for d in unit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        if !clsDecls.contains cd.name then
          clsOrder := clsOrder ++ [cd.name]
        clsDecls := clsDecls.insert cd.name cd
  -- 1. Resolve and validate single public non-virtual base specifiers
  let mut parentMap : Std.HashMap String String := {}
  for clsNm in clsOrder do
    let cd := clsDecls.get! clsNm
    let some ci := sym0.classes.get? clsNm
      | throw s!"unknown class '{clsNm}' in hierarchy builder"
    if cd.isUnion && !cd.bases.isEmpty then
      throw s!"union '{clsNm}' cannot inherit from a base class"
    if cd.bases.length > 1 then
      throw (s!"multiple inheritance on class '{clsNm}' is unsupported in C++0 " ++
        s!"(found {cd.bases.length} base classes; only single public inheritance is supported)")
    if let [bs] := cd.bases then
      if bs.isVirtual then
        throw s!"virtual base class on '{clsNm}' is unsupported in C++0"
      let effAcc := bs.access.getD (if cd.isClass then .private_ else .public_)
      if effAcc != .public_ then
        throw (s!"non-public inheritance on '{clsNm}' is unsupported in C++0 " ++
          "(use ': public Base')")
      let us := clsScopeUsings sym0 ci
      let some baseCanon ← resolveClassInScope sym0 ci.nsPath us bs.basePath bs.isGlobal
        | throw s!"unknown base class '{String.intercalate "::" bs.basePath}' for '{clsNm}'"
      if baseCanon == clsNm then
        throw s!"cyclic inheritance: class '{clsNm}' cannot inherit from itself"
      let some baseCi := sym0.classes.get? baseCanon
        | throw s!"unknown base class '{baseCanon}' for '{clsNm}'"
      if baseCi.isUnion then
        throw s!"class '{clsNm}' cannot inherit from union '{baseCanon}'"
      let some baseCd := clsDecls.get? baseCanon
        | throw s!"base class '{baseCanon}' of '{clsNm}' must be a complete class definition"
      if baseCd.isFinal then
        throw s!"class '{clsNm}' cannot inherit from 'final' class '{baseCanon}'"
      parentMap := parentMap.insert clsNm baseCanon
  -- 2. Cycle check, ancestor chains, and deterministic topological sort (roots before derived)
  let maxDepth := clsOrder.length + 1
  let mut ancestorsMap : Std.HashMap String (List String) := {}
  for clsNm in clsOrder do
    let mut chain : List String := []
    let mut cur := clsNm
    let mut steps := 0
    while true do
      match parentMap.get? cur with
      | none => break
      | some p =>
        steps := steps + 1
        if p == clsNm || chain.contains p || steps > maxDepth then
          throw s!"cyclic inheritance hierarchy involving class '{clsNm}'"
        chain := chain ++ [p]
        cur := p
    ancestorsMap := ancestorsMap.insert clsNm chain
  let mut topoOrder : List String := []
  let mut placed : Std.HashSet String := {}
  for _ in [:clsOrder.length] do
    for clsNm in clsOrder do
      if !placed.contains clsNm then
        let pReady := match parentMap.get? clsNm with
          | none => true
          | some p => placed.contains p
        if pReady then
          placed := placed.insert clsNm
          topoOrder := topoOrder ++ [clsNm]
  -- Populate `ancestors` and `baseClass` in `sym` immediately so covariance checks see them
  let mut sym := sym0
  for clsNm in topoOrder do
    if let some ci := sym.classes.get? clsNm then
      let ci' := {
        ci with
        baseClass := parentMap.get? clsNm
        ancestors := ancestorsMap.getD clsNm []
      }
      sym := { sym with classes := sym.classes.insert clsNm ci' }
  -- 3. Validate polymorphism, virtual slots, `override`/`final`/`= 0`, covariant returns, abstract
  let mut slotsByClass : Std.HashMap String (List VirtualSlotSpec) := {}
  let mut isAbsMap : Std.HashMap String Bool := {}
  let mut unimplMap : Std.HashMap String (Option String) := {}
  let mut childrenMap : Std.HashMap String (List String) := {}
  let mut polyRoots : List String := []
  for clsNm in topoOrder do
    if let some p := parentMap.get? clsNm then
      childrenMap := childrenMap.insert p ((childrenMap.getD p []) ++ [clsNm])
    let cd := clsDecls.get! clsNm
    let ci := sym.classes.get! clsNm
    let declVirt := classDeclaresVirtual cd
    let (isPoly, pRoot?) ← match parentMap.get? clsNm with
      | some p =>
        let pCi := sym.classes.get! p
        if !pCi.isPolymorphic && declVirt then
          throw (s!"polymorphic class '{clsNm}' cannot inherit from non-polymorphic base " ++
            s!"'{p}' (declare 'virtual ~{pCi.rawName}()' or a 'virtual' method on '{p}')")
        pure (pCi.isPolymorphic, pCi.polyRoot)
      | none =>
        let pr := if declVirt then some clsNm else none
        if declVirt then polyRoots := polyRoots ++ [clsNm]
        pure (declVirt, pr)
    -- Destructor virtual / override / final rules
    let parentCi? := (parentMap.get? clsNm).bind (sym.classes.get? ·)
    let baseVirtDtor := parentCi?.map (·.hasVirtualDtor) |>.getD false
    let baseFinalDtor := parentCi?.map (·.dtorIsFinal) |>.getD false
    if baseFinalDtor then
      throw (s!"class '{clsNm}' cannot override 'final' virtual destructor of " ++
        s!"'{parentMap.getD clsNm ""}'")
    if let some dt := cd.dtor then
      if dt.isOverride && !baseVirtDtor then
        throw (s!"destructor '~{clsNm}' marked 'override' does not override a virtual " ++
          "base destructor")
      if !dt.isPureVirtual && dt.body.isNone then
        throw s!"destructor '~{clsNm}' is declared without a definition"
    let hasVirtDtor := baseVirtDtor ||
      (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal || d.isPureVirtual)
        |>.getD false)
    let dtorIsFinal := cd.dtor.map (·.isFinal) |>.getD false
    let vdtorTbl := if hasVirtDtor then pRoot?.map (fun r => s!"{r}__vtbl__dtor") else none
    -- Virtual method slots
    let mut curSlots : List VirtualSlotSpec :=
      match parentMap.get? clsNm with
      | some p => slotsByClass.getD p []
      | none => []
    let mut updatedMethods : List MethodDecl := []
    for m in cd.methods do
      let matchIdx? := curSlots.findIdx? fun sl =>
        sl.methodName == m.name && sl.isConst == m.isConst &&
          paramTypesEqCore true sl.params m.params sym
      match matchIdx? with
      | some idx =>
        let sl := curSlots[idx]!
        if m.isStatic then
          throw (s!"static method '{clsNm}::{m.name}' cannot hide or override virtual " ++
            s!"method '{sl.introClass}::{m.name}'")
        if sl.curDecl.isFinal then
          throw (s!"method '{clsNm}::{m.name}' cannot override 'final' virtual method " ++
            s!"'{sl.curImplClass}::{m.name}'")
        checkOverrideReturnCompat sym clsNm m.name m.retTy sl.curDecl.retTy
        if !m.isPureVirtual && m.body.isNone then
          throw (s!"virtual method '{clsNm}::{m.name}' is declared without a body " ++
            "(add '{ ... }' or '= 0')")
        let canonRet :=
          if retTypeCanonEq sym m.retTy sl.retTy then sl.retTy else m.retTy
        let canonParams := (sl.params.zip m.params).map fun (sp, mp) =>
          { mp with ty := { sp.ty with isConst := mp.ty.isConst } }
        let m' := { m with isVirtual := true, retTy := canonRet, params := canonParams }
        curSlots := curSlots.set idx { sl with curImplClass := clsNm, curDecl := m' }
        updatedMethods := updatedMethods ++ [m']
      | none =>
        if m.isOverride then
          let hasSameNameVirt := curSlots.any (·.methodName == m.name)
          if hasSameNameVirt then
            throw (s!"method '{clsNm}::{m.name}' marked 'override' does not match parameter " ++
              "types or 'const' qualifier of base virtual method")
          else
            throw (s!"method '{clsNm}::{m.name}' marked 'override' does not override any " ++
              "base class virtual method")
        if m.isVirtual then
          if !m.isPureVirtual && m.body.isNone then
            throw (s!"virtual method '{clsNm}::{m.name}' is declared without a body " ++
              "(add '{ ... }' or '= 0')")
          let sKey := computeSlotKey sym cd.methods m
          let vtblNm := s!"{clsNm}__vtbl__{sKey}"
          let newSlot : VirtualSlotSpec := {
            introClass := clsNm, slotKey := sKey, vtableName := vtblNm
            methodName := m.name, retTy := m.retTy, params := m.params, isConst := m.isConst
            curImplClass := clsNm, curDecl := m
          }
          curSlots := curSlots ++ [newSlot]
        updatedMethods := updatedMethods ++ [m]
    clsDecls := clsDecls.insert clsNm { cd with methods := updatedMethods }
    slotsByClass := slotsByClass.insert clsNm curSlots
    let unimplMeth? := (curSlots.find? fun sl => sl.curDecl.isPureVirtual).map (·.methodName)
    let unimplDtor? :=
      if cd.dtor.map (·.isPureVirtual) |>.getD false then some s!"~{clsNm}" else none
    let unimpl? := unimplMeth?.orElse (fun () => unimplDtor?)
    isAbsMap := isAbsMap.insert clsNm unimpl?.isSome
    unimplMap := unimplMap.insert clsNm unimpl?
    let ci' := {
      ci with
      isPolymorphic := isPoly, polyRoot := pRoot?
      isAbstract := unimpl?.isSome, unimplPureMethod := unimpl?
      hasVirtualDtor := hasVirtDtor, dtorIsFinal, vdtorTableName := vdtorTbl
    }
    sym := { sym with classes := sym.classes.insert clsNm ci' }
  -- 4. DFS-preorder `u32 __vtag` & subtree range `[vtagLo, vtagLo + vtagCount)` per polyRoot
  let mut vtags : Std.HashMap String (Option Nat) := {}
  let mut ranges : Std.HashMap String (Nat × Nat) := {}
  let mut concreteSubs : Std.HashMap String (List String) := {}
  for root in polyRoots do
    let (_, vt', rg', sb') :=
      dfsAssignVtags childrenMap isAbsMap root 0 vtags ranges concreteSubs
    vtags := vt'
    ranges := rg'
    concreteSubs := sb'
  -- 5. Transform struct fields (`u32 __vtag` on polyRoot; `struct Base __base` on derived),
  -- recompute SysV LP64 layouts in topological order, inject `VTAG*`, and force `.memOnly`
  let u32ConstTy := QualType.mkConst CppType.u32
  for clsNm in topoOrder do
    let cd := clsDecls.get! clsNm
    let ci := sym.classes.get! clsNm
    for f in cd.fields do
      if f.name == some "__vtag" || f.name == some "__base" then
        throw s!"field name '{f.name.getD ""}' in '{clsNm}' is reserved by C++0 object layout"
      if let some subCls := classNameOfTypeH? sym f.ty.ty then
        if let some subCi := sym.classes.get? subCls then
          if subCi.isAbstract then
            throw (s!"field '{clsNm}::{f.name.getD "_"}' cannot have abstract class type " ++
              s!"'{subCls}' by value (use '{subCls} *' or '{subCls} &')")
    let hdrField? : Option (CppFieldDecl × FieldInfo) :=
      match ci.baseClass with
      | some b =>
        let bTy := QualType.plain (.structTag [b] false)
        some ({ name := some "__base", ty := bTy, access := .public_ },
              { name := "__base", ty := bTy, access := .public_ })
      | none =>
        if ci.isPolymorphic then
          let vtTy := QualType.plain CppType.u32
          some ({ name := some "__vtag", ty := vtTy, access := .public_ },
                { name := "__vtag", ty := vtTy, access := .public_ })
        else none
    let newCppFields := match hdrField? with
      | some (cf, _) => cf :: cd.fields
      | none => cd.fields
    let newFieldInfos := match hdrField? with
      | some (_, fi) => fi :: ci.fields
      | none => ci.fields
    let mut c0FieldDecls : List FieldDecl := []
    for f in newCppFields do
      let c0ty ← qualTypeToLayoutC0Type sym f.ty
      c0FieldDecls := c0FieldDecls ++ [{ name := f.name, ty := c0ty, bitWidth := f.bitWidth }]
    let lenv := buildCppLayoutEnv sym
    let (szBytes, alBytes, fLocs) ←
      if c0FieldDecls.isEmpty then pure (1, 1, [])
      else
        let lay ← layoutAggregate lenv cd.isUnion c0FieldDecls
        pure (lay.size, lay.align, lay.fields)
    -- Merge accessible inherited constants & type aliases from direct base (already transitive!)
    let mut mergedConsts : Std.HashMap String (QualType × Int) := {}
    let mut mergedAliases : Std.HashMap String QualType := {}
    if let some b := ci.baseClass then
      if let some bCi := sym.classes.get? b then
        for (k, v) in bCi.consts.toList do
          if k != "VTAG" && k != "VTAG_LO" && k != "VTAG_COUNT" then
            mergedConsts := mergedConsts.insert k v
        for (k, v) in bCi.typeAliases.toList do
          mergedAliases := mergedAliases.insert k v
    for (k, v) in ci.consts.toList do
      mergedConsts := mergedConsts.insert k v
    for (k, v) in ci.typeAliases.toList do
      mergedAliases := mergedAliases.insert k v
    let myVtag := vtags.getD clsNm none
    let (myLo, myCnt) := ranges.getD clsNm (0, 0)
    if ci.isPolymorphic then
      mergedConsts := mergedConsts.insert "VTAG_LO" (u32ConstTy, Int.ofNat myLo)
      mergedConsts := mergedConsts.insert "VTAG_COUNT" (u32ConstTy, Int.ofNat myCnt)
      if let some vt := myVtag then
        mergedConsts := mergedConsts.insert "VTAG" (u32ConstTy, Int.ofNat vt)
    let newKind : ClassKind :=
      if ci.isPolymorphic then .memOnly else ci.kind
    let ciFinal : ClassInfo := {
      ci with
      vtag := myVtag, vtagLo := myLo, vtagCount := myCnt
      kind := newKind
      sizeBytes := szBytes, alignBytes := alBytes, fieldLocs := fLocs
      fields := newFieldInfos
      consts := mergedConsts, typeAliases := mergedAliases
    }
    sym := { sym with classes := sym.classes.insert clsNm ciFinal }
    clsDecls := clsDecls.insert clsNm { cd with fields := newCppFields }
  -- 6. Emit `.classDecl`s in topological base-before-derived order at their first class slot
  let topoClassDecls : List CppDecl :=
    topoOrder.map fun nm => CppDecl.classDecl (clsDecls.get! nm)
  let mut emittedClasses := false
  let mut outDecls : List CppDecl := []
  for d in unit.decls do
    match d with
    | .classDecl cd =>
      if cd.isForwardDecl then
        outDecls := outDecls ++ [d]
      else if !emittedClasses then
        emittedClasses := true
        outDecls := outDecls ++ topoClassDecls
    | other =>
      outDecls := outDecls ++ [other]
  sym ← evalDeferredStaticAsserts sym
  let plan : HierarchyPlan := { slotsByClass, concreteSubs, topoClasses := topoOrder }
  pure ({ decls := outDecls }, sym, plan)

end LeanQbe.T.Frontend.C0.Cpp
