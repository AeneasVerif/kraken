/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Parser
public import LeanQbe.T.Frontend.C0.Cpp.EmitC0
public import LeanQbe.T.Frontend.C0.Cpp.Mangle
public import LeanQbe.T.Frontend.C0.Cpp.ConstRef
public import LeanQbe.T.Frontend.C0.Cpp.ClassRaiiLower
public import LeanQbe.T.Frontend.C0.Cpp.Obj.Hierarchy
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Classes, Static Dispatch, Visibility, Constructors & Lexical RAII (`ClassRaii`)

Implements PR-CPP-2 (Passes 1b, 3 class hooks, 4 RAII, and re-exports Pass 5 `lowerClassesAndSroa`):
* `collectClasses` (Pass 1b): validates & resolves class methods/ctors/dtors (including
  out-of-line `Cls::m`, `Cls::Cls`, `Cls::~Cls`), computes deep `.regHandle`/`.sroa`/`.memOnly`
  classifications and recursive `hasSubobjDtor` fixpoint, enforces visibility metadata, and
  populates `SymbolTable` (`ClassInfo` + `fnByMangled` for Pass 6 reference lowering).
* `resolveAndMergeClasses`: resolves member signatures and merges out-of-line member definitions
  into their `ClassDecl` so Pass 3 checks all class members with exact `enclosingClass`/`this`.
* `classHooks : ResolveHooks` & `checkClassBodies` (Pass 3): resolves `obj.m`, `ptr->m`,
  `Cls::static_m`, `Cls::init`/`Cls::destroy`, `Cls(args)`, `C x(args)`, unqualified member
  fields/methods/`static constexpr`; enforces `public:`/`private:`, `const`-method discipline,
  non-copyable RAII classes, deleted copy constructors, and fail-closed non-SROA stack locals.
* `insertRaiiDtors` (Pass 4): deterministic lexical-scope RAII destructor insertion covering all
  8 control-flow paths (normal block exit, `return` eval-before-dtor temp, nested `break`, nested
  `continue` + `for`-init vs `for`-body, `switch` arms, forward `goto` leaving scope + rejecting
  init-bypassing `goto`, recursive reverse-order member-subobject destruction, and shadowing-safe
  alpha-renaming).
* `compileCpp0ClassRaii`: full PR-CPP-2 pipeline emitting a pure `C0.TranslationUnit`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Pass 1b: Out-of-Line Resolution & `collectClasses` -/

private def paramTypesEq (a b : List ParamDecl) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) => { pa.ty with isConst := false } == { pb.ty with isConst := false }

private def clsScopeUsings (sym : SymbolTable) (ci : ClassInfo) : ScopeUsings :=
  (sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases }

private def resolveParamListInCls (sym : SymbolTable) (ci : ClassInfo) (desc : String)
    (ps : List ParamDecl) : Except String (List ParamDecl) := do
  let us := clsScopeUsings sym ci
  ps.mapM fun p => do
    let rty ← resolveTypeInScope sym ci.nsPath us p.ty
    if rty.hasAuto then
      throw s!"C++0 does not allow 'auto' in parameter type of '{desc}'"
    pure { p with ty := rty }

private def resolveClassDeclSigs (sym : SymbolTable) (cd : ClassDecl) :
    Except String ClassDecl := do
  let some ci := sym.classes.get? cd.name
    | throw s!"unknown class '{cd.name}' during collectClasses"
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

/-- Resolve in-class method/ctor signatures and merge out-of-line `Cls::m`, `Cls::Cls`, and
`Cls::~Cls` definitions into their corresponding `ClassDecl`. -/
def resolveAndMergeClasses (sym : SymbolTable) (unit : CppUnit) : Except String CppUnit := do
  let mut clsMap : Std.HashMap String ClassDecl := {}
  for d in unit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        let cd' ← resolveClassDeclSigs sym cd
        clsMap := clsMap.insert cd.name cd'
  for d in unit.decls do
    match d with
    | .fnDecl fd =>
      if let some [clsCanon] := fd.qualClass then
        let some cd := clsMap.get? clsCanon
          | throw s!"unknown class '{clsCanon}' in out-of-line method '{fd.name}'"
        let idx? := cd.methods.findIdx? fun m =>
          m.name == fd.name && m.isConst == fd.isConstMethod && paramTypesEq m.params fd.params
        let some idx := idx?
          | throw (s!"out-of-line method '{clsCanon}::{fd.name}' does not match any " ++
              s!"declaration in class '{clsCanon}' (check signature and 'const' qualifier)")
        let orig := cd.methods[idx]!
        if orig.body.isSome && fd.body.isSome then
          throw s!"duplicate definition of method '{clsCanon}::{fd.name}'"
        if orig.retTy != fd.retTy then
          throw (s!"out-of-line method '{clsCanon}::{fd.name}' return type " ++
            "does not match declaration")
        let mergedParams := (orig.params.zip fd.params).map fun (op, fp) => {
          op with
          name := fp.name.orElse (fun () => op.name)
          defaultVal := op.defaultVal.orElse (fun () => fp.defaultVal)
        }
        let mergedM : MethodDecl := {
          orig with
          params := mergedParams
          body := fd.body.orElse (fun () => orig.body)
          isInline := orig.isInline || fd.isInline
          pragmas := orig.pragmas ++ fd.pragmas
        }
        clsMap := clsMap.insert clsCanon { cd with methods := cd.methods.set idx mergedM }
    | .outOfLineCtor [clsCanon] ctor =>
      let some cd := clsMap.get? clsCanon
        | throw s!"unknown class '{clsCanon}' in out-of-line constructor"
      let idx? := cd.ctors.findIdx? fun c => paramTypesEq c.params ctor.params
      let some idx := idx?
        | throw s!"out-of-line constructor '{clsCanon}::{clsCanon}' matches no in-class declaration"
      let orig := cd.ctors[idx]!
      if orig.isDeleted then
        throw s!"cannot define deleted constructor of '{clsCanon}'"
      if orig.body.isSome && ctor.body.isSome then
        throw s!"duplicate definition of constructor '{clsCanon}::{clsCanon}'"
      let mergedParams := (orig.params.zip ctor.params).map fun (op, fp) => {
        op with
        name := fp.name.orElse (fun () => op.name)
        defaultVal := op.defaultVal.orElse (fun () => fp.defaultVal)
      }
      let mergedC : CtorDecl := {
        orig with
        params := mergedParams, inits := ctor.inits
        body := ctor.body.orElse (fun () => orig.body)
        isInline := orig.isInline || ctor.isInline
      }
      clsMap := clsMap.insert clsCanon { cd with ctors := cd.ctors.set idx mergedC }
    | .outOfLineDtor [clsCanon] dtor =>
      let some cd := clsMap.get? clsCanon
        | throw s!"unknown class '{clsCanon}' in out-of-line destructor"
      let some orig := cd.dtor
        | throw s!"out-of-line destructor '{clsCanon}::~{clsCanon}' has no in-class declaration"
      if orig.body.isSome && dtor.body.isSome then
        throw s!"duplicate definition of destructor '{clsCanon}::~{clsCanon}'"
      let mergedD : DtorDecl := {
        orig with
        body := dtor.body.orElse (fun () => orig.body)
        isInline := orig.isInline || dtor.isInline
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

private partial def qualTypeHasDtor (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.ty with
  | .array elem _ => qualTypeHasDtor sym elem
  | .structTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => ci.needsDtor
    | none => false
  | _ => false

private def registerMethodFnInfos (sym : SymbolTable) (ci : ClassInfo) (mi : MethodInfo) :
    SymbolTable := Id.run do
  let mut byM := sym.fnByMangled
  let mkInfo (mName : String) (params : List ParamDecl) (retTy : QualType)
      (isStatic isInline : Bool) : FnInfo := {
    mangledName := mName, stem := mName, nsPath := ci.nsPath, rawName := mi.methodName
    retTy, params, isExternC := false, isStatic, isInline, hasDef := true
  }
  if mi.isStatic then
    byM := byM.insert mi.mangledName
      (mkInfo mi.mangledName mi.params mi.retTy mi.isInline mi.isInline)
  else
    let useMemThis := (ci.kind matches .regHandle _) && mi.isConst && methodUsesMemThis sym ci mi
    let baseThisParam : ParamDecl :=
      if (ci.kind matches .regHandle _) && mi.isConst && !useMemThis then
        { ty := { ty := .structTag [ci.canonName] false, isConst := true }, name := some "c0_this" }
      else
        let inner : QualType := { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
        { ty := QualType.plain (.ptr inner)
          name := some "c0_this" }
    byM := byM.insert mi.mangledName
      (mkInfo mi.mangledName (baseThisParam :: mi.params) mi.retTy mi.isInline mi.isInline)
    if useMemThis then
      let clsTy : QualType := { ty := .structTag [ci.canonName] false, isConst := true }
      let pThis : ParamDecl := { ty := clsTy, name := some "c0_this" }
      byM := byM.insert s!"{mi.mangledName}__cval"
        (mkInfo s!"{mi.mangledName}__cval" (pThis :: mi.params) mi.retTy true true)
    if (ci.kind matches .regHandle _) && !mi.isConst then
      let clsTy := QualType.plain (.structTag [ci.canonName] false)
      let pThis : ParamDecl := { ty := clsTy, name := some "c0_this" }
      let rTy := if mi.retTy.ty == .void then clsTy else QualType.plain (.tuple [clsTy, mi.retTy])
      byM := byM.insert s!"{mi.mangledName}__val"
        (mkInfo s!"{mi.mangledName}__val" (pThis :: mi.params) rTy true true)
    if let .sroa flat := ci.kind then
      let thisPs := flat.map fun (sf, t) =>
        { ty := { t with isConst := mi.isConst || t.isConst }
          name := some s!"c0_this__f_{sf}" : ParamDecl }
      let rTy :=
        if mi.isConst then mi.retTy
        else if mi.retTy.ty == .void then
          match flat with
          | [(_, t0)] => t0
          | _ => QualType.plain (.tuple (flat.map (·.2)))
        else QualType.plain (.tuple ((flat.map (·.2)) ++ [mi.retTy]))
      byM := byM.insert s!"{mi.mangledName}__sroa"
        (mkInfo s!"{mi.mangledName}__sroa" (thisPs ++ mi.params) rTy true true)
  return { sym with fnByMangled := byM }

private def registerCtorDtorFnInfos (sym : SymbolTable) (ci : ClassInfo) : SymbolTable := Id.run do
  let mut byM := sym.fnByMangled
  let clsTy := QualType.plain (.structTag [ci.canonName] false)
  let ptrThis : ParamDecl := { ty := QualType.plain (.ptr clsTy), name := some "c0_this" }
  let mkInfo (mName : String) (params : List ParamDecl) (retTy : QualType) : FnInfo := {
    mangledName := mName, stem := mName, nsPath := ci.nsPath, rawName := mName
    retTy, params, isExternC := false, isStatic := true, isInline := true, hasDef := true
  }
  let ctorList : List (String × List ParamDecl) :=
    if ci.ctors.isEmpty then [(s!"{ci.canonName}__ctor", [])]
    else ci.ctors.map fun c => (c.mangledName, c.params)
  for (cm, ps) in ctorList do
    byM := byM.insert s!"{cm}__mem" (mkInfo s!"{cm}__mem" (ptrThis :: ps) (QualType.plain .void))
    byM := byM.insert s!"{cm}__val" (mkInfo s!"{cm}__val" ps clsTy)
    if let .sroa flat := ci.kind then
      let rTy := match flat with
        | [(_, t0)] => t0
        | _ => QualType.plain (.tuple (flat.map (·.2)))
      byM := byM.insert s!"{cm}__sroa" (mkInfo s!"{cm}__sroa" ps rTy)
  if let some dm := ci.dtorMangledName then
    byM := byM.insert s!"{dm}__mem" (mkInfo s!"{dm}__mem" [ptrThis] (QualType.plain .void))
    byM := byM.insert s!"{dm}__val"
      (mkInfo s!"{dm}__val" [{ ty := clsTy, name := some "c0_this" }] (QualType.plain .void))
    if let .sroa flat := ci.kind then
      let thisPs := flat.map fun (sf, t) =>
        { ty := t, name := some s!"c0_this__f_{sf}" : ParamDecl }
      byM := byM.insert s!"{dm}__sroa" (mkInfo s!"{dm}__sroa" thisPs (QualType.plain .void))
  return { sym with fnByMangled := byM }

/-- Look up `(declCls, declCi, overloads)` for `meth` starting at `clsCanon` and walking
single-inheritance ancestors `[clsCanon, Parent, GrandParent, ...]`. -/
def lookupClassMethodsInHierarchy (sym : SymbolTable) (clsCanon meth : String) :
    Option (String × ClassInfo × List MethodInfo) := do
  let ci ← sym.classes.get? clsCanon
  for anc in clsCanon :: ci.ancestors do
    if let some ancCi := sym.classes.get? anc then
      let cands := ancCi.methods.getD meth []
      if !cands.isEmpty then
        return (anc, ancCi, cands)
  none

/-- Fail closed if `clsCanon` is an abstract class (unimplemented `= 0` virtual method/dtor). -/
def checkClassNotAbstract (sym : SymbolTable) (clsCanon ctxDesc : String) :
    Except String Unit := do
  if let some ci := sym.classes.get? clsCanon then
    if ci.isAbstract then
      let pureNm := ci.unimplPureMethod.getD "pure virtual method"
      throw (s!"{ctxDesc}: cannot instantiate abstract class '{clsCanon}' " ++
        s!"(unimplemented pure virtual '{pureNm}')")

/-- Pass 1b core: collect class methods, constructors, destructors, visibility, deep
`.regHandle`/`.sroa`/`.memOnly` classification, virtual slot metadata, and recursive
`hasSubobjDtor` into `SymbolTable` using a precomputed `HierarchyPlan`. -/
def collectClassesWithPlan (plan : HierarchyPlan) (mergedUnit : CppUnit) (sym : SymbolTable) :
    Except String SymbolTable := do
  let mut classDecls : List ClassDecl := []
  for d in mergedUnit.decls do
    if let .classDecl cd := d then
      if !cd.isForwardDecl then
        classDecls := classDecls ++ [cd]
  -- 1. Seed `hasUserDtor` accurately (respecting `= default`)
  let mut curSym := sym
  for cd in classDecls do
    if let some ci := curSym.classes.get? cd.name then
      let userDtor := match cd.dtor with
        | some d => !d.isDefaulted
        | none => false
      let ci1 := { ci with hasUserDtor := userDtor }
      curSym := { curSym with classes := curSym.classes.insert cd.name ci1 }
  -- 2. Fixpoint: compute `hasSubobjDtor` and deep `ClassKind` (handles nested SROA/RAII/base)
  let rounds := classDecls.length + 2
  for _ in [:rounds] do
    let mut changed := false
    for cd in classDecls do
      if let some ci := curSym.classes.get? cd.name then
        let subDtor := ci.fields.any fun f => qualTypeHasDtor curSym f.ty
        let newKind :=
          classifyClassKindDeep curSym ci.isUnion ci.sizeBytes ci.fields cd.fields ci.isPolymorphic
        let dtorNm :=
          if ci.hasUserDtor || subDtor || ci.hasVirtualDtor then some s!"{ci.canonName}__dtor"
          else none
        if subDtor != ci.hasSubobjDtor || newKind != ci.kind || dtorNm != ci.dtorMangledName then
          changed := true
          let ci' := {
            ci with hasSubobjDtor := subDtor, kind := newKind, dtorMangledName := dtorNm
          }
          curSym := { curSym with classes := curSym.classes.insert cd.name ci' }
    if !changed then break
  -- 3. Populate methods, constructors, destructor access sentinel, and `fnByMangled`
  for cd in classDecls do
    let some ci0 := curSym.classes.get? cd.name | continue
    let clsSlots := plan.slotsByClass.getD cd.name []
    -- Group methods by name to detect overloading
    let mut grouped : Std.HashMap String (List MethodDecl) := {}
    for m in cd.methods do
      let prev := grouped.getD m.name []
      if prev.any fun p => p.isConst == m.isConst && paramTypesEq p.params m.params then
        throw s!"duplicate method signature '{cd.name}::{m.name}'"
      grouped := grouped.insert m.name (prev ++ [m])
    let mut methMap : Std.HashMap String (List MethodInfo) := {}
    for (mNm, mDecls) in grouped.toList do
      let isOv := mDecls.length > 1
      let mut infos : List MethodInfo := []
      for m in mDecls do
        let stem := s!"{cd.name}__{mNm}"
        let baseMangled := mangleFnName stem (m.params.map (·.ty)) isOv false
        let hasConstTwin := mDecls.any fun other =>
          other.isConst != m.isConst && paramTypesEq other.params m.params
        let finalMangled := if hasConstTwin && m.isConst then s!"{baseMangled}__c" else baseMangled
        let slot? := clsSlots.find? fun sl =>
          sl.methodName == mNm && sl.isConst == m.isConst && paramTypesEq sl.params m.params
        let isVirt := m.isVirtual || slot?.isSome
        infos := infos ++ [{
          mangledName := finalMangled, className := cd.name, methodName := mNm
          retTy := m.retTy, params := m.params, access := m.access
          isConst := m.isConst, isStatic := m.isStatic, isInline := m.isInline
          isVirtual := isVirt, isOverride := m.isOverride, isFinal := m.isFinal
          isPureVirtual := m.isPureVirtual, hasBody := m.body.isSome
          vtableRoot := slot?.map (·.introClass)
          vtableName := slot?.map (·.vtableName)
        }]
      methMap := methMap.insert mNm infos
    -- Record private/protected/public destructor access sentinel under key `"~dtor"`
    if let some d := cd.dtor then
      if let some dm := ci0.dtorMangledName then
        methMap := methMap.insert "~dtor" [{
          mangledName := dm, className := cd.name, methodName := "~dtor"
          retTy := QualType.plain .void, params := [], access := d.access
          isConst := false, isStatic := false, isInline := true
          isVirtual := ci0.hasVirtualDtor, isFinal := d.isFinal
          isPureVirtual := d.isPureVirtual, hasBody := true
        }]
    -- Constructors
    let isCtorOv := cd.ctors.length > 1
    let mut ctorInfos : List CtorInfo := []
    for c in cd.ctors do
      if ctorInfos.any fun prev => paramTypesEq prev.params c.params then
        throw s!"duplicate constructor signature in class '{cd.name}'"
      let mName := mangleFnName s!"{cd.name}__ctor" (c.params.map (·.ty)) isCtorOv false
      ctorInfos := ctorInfos ++ [{
        mangledName := mName, className := cd.name, params := c.params
        access := c.access, isExplicit := c.isExplicit, isDeleted := c.isDeleted
      }]
    let ciFinal : ClassInfo := { ci0 with methods := methMap, ctors := ctorInfos }
    curSym := { curSym with classes := curSym.classes.insert cd.name ciFinal }
    for (_, mis) in methMap.toList do
      for mi in mis do
        if mi.methodName != "~dtor" && !mi.isPureVirtual then
          curSym := registerMethodFnInfos curSym ciFinal mi
    curSym := registerCtorDtorFnInfos curSym ciFinal
  pure curSym

/-- Pass 1b entry point (standalone PR-CPP-2 compatible): builds hierarchies if needed and
collects all class metadata into `SymbolTable`. -/
def collectClasses (unit : CppUnit) (sym : SymbolTable) : Except String SymbolTable := do
  let (mergedUnit, symH, plan) ← buildClassHierarchies unit sym
  collectClassesWithPlan plan mergedUnit symH

/-! ## Overload & Default-Argument Resolution for Methods & Constructors -/

private def unwrapUnscopedEnumCR (sym : SymbolTable) (t : CppType) : CppType :=
  match t with
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then t else ei.baseTy.ty
    | none => t
  | _ => t

/-- Score how well argument `arg` matches parameter type `paramTy`:
`some 0` = exact match, `some 1` = valid standard C0 conversion, `none` = incompatible. -/
private def matchParamRank (sym : SymbolTable) (paramTy : QualType) (arg : TypedExpr) :
    Option Nat :=
  match checkAssignCompat sym paramTy arg "overload check" with
  | .error _ => none
  | .ok () =>
    let sVal := arg.ty.stripRef
    let sTy := unwrapUnscopedEnumCR sym sVal.ty
    let pTy := unwrapUnscopedEnumCR sym paramTy.ty
    let isExact := match pTy with
      | .ref inner =>
        let iTy := unwrapUnscopedEnumCR sym inner.ty
        sTy == iTy && (inner.isConst || !sVal.isConst)
      | .rvalRef inner =>
        let iTy := unwrapUnscopedEnumCR sym inner.ty
        !arg.isLVal && sTy == iTy && (inner.isConst || !sVal.isConst)
      | .ptr pIn =>
        match sTy with
        | .ptr sIn => pIn.ty == sIn.ty && pIn.isConst == sIn.isConst
        | _ => false
      | _ => sTy == pTy
    some (if isExact then 0 else 1)

/-- Score a candidate parameter list against `targs` (allowing trailing default arguments). -/
private def scoreCandidateParams (sym : SymbolTable) (params : List ParamDecl)
    (targs : List TypedExpr) : Option Nat := Id.run do
  if targs.length > params.length then return none
  for p in params.drop targs.length do
    if p.defaultVal.isNone then return none
  let mut maxRank : Nat := 0
  for (p, a) in params.zip targs do
    match matchParamRank sym p.ty a with
    | none => return none
    | some r => if r > maxRank then maxRank := r
  return some maxRank

private def checkClassDtorAccessible (ctx : CheckCtx) (clsCanon : String) : Except String Unit := do
  if let some ci := ctx.sym.classes.get? clsCanon then
    for anc in clsCanon :: ci.ancestors do
      if let some ancCi := ctx.sym.classes.get? anc then
        if let some [dInfo] := ancCi.methods.get? "~dtor" then
          checkMemberAccess ctx.sym ctx.enclosingClass anc dInfo.access s!"destructor '~{anc}'"

private def checkClassCopyableImpl (ctx : CheckCtx) (qt : QualType) : Except String Unit := do
  if qt.isAnyRef then return ()
  if let some clsCanon := classNameOfQualType? ctx.sym qt then
    if let some ci := ctx.sym.classes.get? clsCanon then
      if ci.hasMoveCtor then
        return ()
      if ci.needsDtor then
        throw (s!"class '{clsCanon}' has a destructor and is non-copyable in C++0 " ++
          "(pass by 'T &' / 'T *' instead of copying by value)")
      if ci.ctors.any fun c => c.isDeleted && isCopyCtorSig clsCanon c.params then
        throw s!"class '{clsCanon}' has a deleted copy constructor and cannot be copied"

private def ctorDominatesRVal (psA psB : List ParamDecl) (targs : List TypedExpr) : Bool :=
  let pairs := (psA.take targs.length).zip ((psB.take targs.length).zip targs)
  let noWorse := pairs.all fun (pa, (pb, a)) =>
    if !a.isLVal then !(pb.ty.isRValRef && pa.ty.isRef) else true
  let better := pairs.any fun (pa, (pb, a)) =>
    !a.isLVal && pa.ty.isRValRef && pb.ty.isRef && pb.ty.stripRef.isConst
  noWorse && better

/-- Resolve the unique best-matching constructor in `ci` for `targs` (supporting default args,
overloaded ctors, implicit default ctor, visibility, and `= delete`). -/
private def resolveCtorCall (chk : CheckExprFn) (ctx : CheckCtx) (ci : ClassInfo)
    (targs : List TypedExpr) (isMemInit : Bool := false) :
    Except String (String × List CppExpr) := do
  -- Implicit default constructor when class declares no user constructors
  if ci.ctors.isEmpty then
    if targs.isEmpty then
      return (s!"{ci.canonName}__ctor", [])
    throw (s!"class '{ci.canonName}' has no matching constructor for " ++
      s!"{targs.length} argument(s)")
  let mut ranked : List (Nat × CtorInfo) := []
  for c in ci.ctors do
    if let some r := scoreCandidateParams ctx.sym c.params targs then
      ranked := ranked ++ [(r, c)]
  if ranked.isEmpty then
    if ci.ctors.length == 1 then
      let c0 := ci.ctors.head!
      if targs.length != c0.params.length then
        throw (s!"constructor '{ci.canonName}::{ci.canonName}' expects " ++
          s!"{c0.params.length} argument(s), got {targs.length}")
      for (p, a) in c0.params.zip targs do
        checkAssignCompat ctx.sym p.ty a s!"constructor '{ci.canonName}'"
    throw (s!"no matching constructor for class '{ci.canonName}' with " ++
      s!"{targs.length} argument(s)")
  let bestRank := ranked.foldl (fun acc (r, _) => Nat.min acc r) 99
  let rawWinners := ranked.filter (·.1 == bestRank) |>.map (·.2)
  let winners := rawWinners.filter fun c =>
    !rawWinners.any fun other => ctorDominatesRVal other.params c.params targs
  let ctor ← match winners with
    | [w] => pure w
    | _ => throw s!"ambiguous constructor call for class '{ci.canonName}'"
  if ctor.isDeleted then
    throw s!"cannot call deleted constructor of class '{ci.canonName}'"
  checkMemberAccess ctx.sym ctx.enclosingClass ci.canonName ctor.access
    s!"constructor of class '{ci.canonName}'"
  let mut finalArgs : List TypedExpr := targs
  for p in ctor.params.drop targs.length do
    let some defE := p.defaultVal | throw "internal error: missing default constructor argument"
    let defCtx := { ctx with curNs := ci.nsPath, curUsings := clsScopeUsings ctx.sym ci }
    let td ← chk defCtx defE
    finalArgs := finalArgs ++ [td]
  let fullCtorParams :=
    if isMemInit then
      let thisP : ParamDecl := {
        ty := QualType.plain (.ptr (QualType.plain (.structTag [ci.canonName] false)))
        name := some "c0_this"
      }
      thisP :: ctor.params
    else ctor.params
  let mut outExprs : List CppExpr := []
  for idx in [:ctor.params.length] do
    let p := ctor.params[idx]!
    let a := finalArgs[idx]!
    let fullIdx := if isMemInit then idx + 1 else idx
    let abi? := match p.ty.ty with
      | .ref inner =>
        some (fnParamRefAbiForSig ctx.sym false (QualType.plain .void) fullCtorParams fullIdx inner)
      | _ => none
    let ce ← coerceAssignCompat ctx.sym p.ty a s!"argument to constructor '{ci.canonName}'" abi?
    if !p.ty.isAnyRef then
      checkValueInitMoveCopy ctx.sym p.ty a s!"argument to constructor '{ci.canonName}'"
      checkClassCopyableImpl ctx p.ty
    outExprs := outExprs ++ [ce]
  pure (ctor.mangledName, outExprs)

/-- Resolve the unique best-matching method in `cands` for receiver constness & `targs`. -/
private def resolveMethodOverload (chk : CheckExprFn) (ctx : CheckCtx) (ci : ClassInfo)
    (methNm : String) (cands : List MethodInfo) (recvIsConst : Bool) (requireStatic : Bool)
    (targs : List TypedExpr) : Except String (MethodInfo × List CppExpr) := do
  let filtered :=
    if requireStatic then cands.filter (·.isStatic)
    else if recvIsConst then cands.filter fun m => m.isConst || m.isStatic
    else cands
  if filtered.isEmpty then
    if requireStatic then
      throw s!"cannot call non-static member function '{ci.canonName}::{methNm}' without an object"
    else
      throw s!"cannot call non-const method '{ci.canonName}::{methNm}' on const object"
  let mut ranked : List (Nat × MethodInfo) := []
  for m in filtered do
    if let some r := scoreCandidateParams ctx.sym m.params targs then
      ranked := ranked ++ [(r, m)]
  if ranked.isEmpty then
    if filtered.length == 1 then
      let m0 := filtered.head!
      if targs.length > m0.params.length then
        throw (s!"too many arguments to method '{ci.canonName}::{methNm}': " ++
          s!"expected {m0.params.length}, got {targs.length}")
      for (p, a) in m0.params.zip targs do
        checkAssignCompat ctx.sym p.ty a s!"argument to '{ci.canonName}::{methNm}'"
    throw (s!"no matching overload for method '{ci.canonName}::{methNm}' with " ++
      s!"{targs.length} argument(s)")
  let bestRank := ranked.foldl (fun acc (r, _) => Nat.min acc r) 99
  let rawWinners := ranked.filter (·.1 == bestRank) |>.map (·.2)
  let winners := rawWinners.filter fun m =>
    !rawWinners.any fun other => ctorDominatesRVal other.params m.params targs
  let winner ← match winners with
    | [w] => pure w
    | [w1, w2] =>
      if !recvIsConst && w1.isConst != w2.isConst && paramTypesEq w1.params w2.params then
        pure (if !w1.isConst then w1 else w2)
      else
        throw s!"ambiguous call to overloaded method '{ci.canonName}::{methNm}'"
    | _ => throw s!"ambiguous call to overloaded method '{ci.canonName}::{methNm}'"
  checkMemberAccess ctx.sym ctx.enclosingClass ci.canonName winner.access
    s!"method '{ci.canonName}::{methNm}'"
  let mut finalArgs : List TypedExpr := targs
  for p in winner.params.drop targs.length do
    let some defE := p.defaultVal | throw "internal error: missing default method argument"
    let defCtx := { ctx with curNs := ci.nsPath, curUsings := clsScopeUsings ctx.sym ci }
    let td ← chk defCtx defE
    finalArgs := finalArgs ++ [td]
  let fullSigParams : List ParamDecl :=
    if winner.isStatic then winner.params
    else
      let useMem := methodUsesMemThis ctx.sym ci winner
      let inner : QualType := { ty := .structTag [ci.canonName] false, isConst := winner.isConst }
      let thisP : ParamDecl :=
        if useMem then { ty := QualType.plain (.ptr inner), name := some "c0_this" }
        else { ty := inner, name := some "c0_this" }
      thisP :: winner.params
  let mut outExprs : List CppExpr := []
  for idx in [:winner.params.length] do
    let p := winner.params[idx]!
    let a := finalArgs[idx]!
    let fullIdx := if winner.isStatic then idx else idx + 1
    let abi? := match p.ty.ty with
      | .ref inner =>
        some (fnParamRefAbiForSig ctx.sym winner.hasMutableReinterpret winner.retTy
          fullSigParams fullIdx inner)
      | _ => none
    let ce ← coerceAssignCompat ctx.sym p.ty a s!"argument to '{ci.canonName}::{methNm}'" abi?
    if !p.ty.isAnyRef then
      checkValueInitMoveCopy ctx.sym p.ty a s!"argument to '{ci.canonName}::{methNm}'"
      checkClassCopyableImpl ctx p.ty
    outExprs := outExprs ++ [ce]
  pure (winner, outExprs)

/-! ## Pass 3: `classHooks : ResolveHooks` & `checkClassBodies` -/

private def splitQualRaw (raw : String) : Bool × List String :=
  if raw.startsWith "::" then
    (true, ((raw.drop 2).toString.splitOn "::").filter (· != ""))
  else
    (false, (raw.splitOn "::").filter (· != ""))

private def projectRecvExprToBase (sym : SymbolTable) (recvE : CppExpr) (subCls baseCls : String)
    (isArrow : Bool) : CppExpr :=
  if subCls == baseCls || recvE == .thisExpr then recvE
  else
    match baseChainDepth sym subCls baseCls with
    | some (d + 1) =>
      if isArrow then
        let b0 := CppExpr.arrow recvE "__base"
        let bk := (List.range d).foldl (fun acc _ => .field acc "__base") b0
        .unary .addrOf bk
      else
        (List.range (d + 1)).foldl (fun acc _ => .field acc "__base") recvE
    | _ => recvE

private def resolveTargetClassForDtor (ctx : CheckCtx) (recvCi : ClassInfo) (rawTgt : String) :
    Except String String := do
  let (isG, parts) := splitQualRaw rawTgt
  if !isG && parts == [recvCi.rawName] then
    return recvCi.canonName
  for anc in recvCi.ancestors do
    if let some ancCi := ctx.sym.classes.get? anc then
      if !isG && parts == [ancCi.rawName] then
        return anc
  if let some c ← resolveClassInScope ctx.sym ctx.curNs ctx.curUsings parts isG then
    return c
  throw s!"unknown class '{rawTgt}' in explicit destructor call '~{rawTgt}()'"

private def handleExplicitDtorCall (ctx : CheckCtx) (recv : TypedExpr) (clsCanon : String)
    (recvCi : ClassInfo) (meth : String) (recvIsConst isArrow : Bool)
    (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  if !targs.isEmpty then
    throw s!"explicit destructor call '{meth}' takes 0 arguments"
  if recvIsConst then
    throw s!"cannot invoke destructor '{meth}' on const object"
  if !isArrow then
    if !recv.isLVal then
      throw s!"cannot invoke destructor '{meth}' on rvalue"
    ctx.checkNotFrozenExpr recv.expr
  let rawTgt := (meth.drop 1).toString
  let tgtCanon ← resolveTargetClassForDtor ctx recvCi rawTgt
  if !isDerivedFrom ctx.sym clsCanon tgtCanon then
    throw s!"explicit destructor '~{rawTgt}' does not match receiver class '{clsCanon}'"
  checkClassDtorAccessible ctx tgtCanon
  checkClassDtorAccessible ctx clsCanon
  let isThisCtorDtor := isArrow && recv.expr == .thisExpr && ctx.inCtorOrDtor
  if recvCi.hasVirtualDtor && !recvCi.isFinal && !isThisCtorDtor then
    let tag := mkVirtDtorDispatchTag clsCanon
    let callE :=
      if isArrow then CppExpr.arrowMethodCall recv.expr tag []
      else CppExpr.methodCall recv.expr tag []
    return some { expr := callE, ty := QualType.plain .void }
  else
    match recvCi.dtorMangledName with
    | some dm =>
      let callE :=
        if isArrow then CppExpr.arrowMethodCall recv.expr dm []
        else CppExpr.methodCall recv.expr dm []
      return some { expr := callE, ty := QualType.plain .void }
    | none =>
      return some { expr := .intLit 0 .none true, ty := QualType.plain .void }

private def handleQualObjectMethodCall (chkDef : CheckExprFn) (ctx : CheckCtx) (recv : TypedExpr)
    (clsCanon meth : String) (recvIsConst isArrow : Bool)
    (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  let (qIsG, qParts) := splitQualRaw meth
  let clsParts := qParts.dropLast
  let mShort := qParts.getLast!
  let some qualCanon ← resolveClassInScope ctx.sym ctx.curNs ctx.curUsings clsParts qIsG
    | throw s!"unknown class qualifier in '{meth}'"
  if !isDerivedFrom ctx.sym clsCanon qualCanon then
    throw s!"'{qualCanon}' is not a base class of '{clsCanon}' in '{meth}'"
  let some (declCls, declCi, cands) := lookupClassMethodsInHierarchy ctx.sym qualCanon mShort
    | throw s!"class '{qualCanon}' has no member function '{mShort}'"
  let (mi, finalArgs) ←
    resolveMethodOverload chkDef ctx declCi mShort cands recvIsConst false targs
  if !isArrow && !mi.isConst && !mi.isStatic then
    if !recv.isLVal then
      throw s!"cannot call mutating method '{declCls}::{mShort}' on rvalue"
    ctx.checkNotFrozenExpr recv.expr
  if isArrow && recv.expr == .thisExpr && !mi.isConst && !mi.isStatic then
    ctx.checkNotFrozenVar "this"
  if mi.isStatic then
    return some {
      expr := .call [mi.mangledName] true finalArgs
      ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
    }
  if mi.isPureVirtual then
    throw s!"cannot statically call pure virtual method '{declCls}::{mShort}'"
  let projRecv := projectRecvExprToBase ctx.sym recv.expr clsCanon declCls isArrow
  let callExpr :=
    if isArrow then CppExpr.arrowMethodCall projRecv mi.mangledName finalArgs
    else CppExpr.methodCall projRecv mi.mangledName finalArgs
  return some {
    expr := callExpr, ty := mi.retTy
    isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
  }

private def handlePlacementInit (chkDef : CheckExprFn) (ctx : CheckCtx) (clsCanon : String)
    (ci : ClassInfo) (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  match targs with
  | ptrArg :: ctorArgs =>
    match ptrArg.ty.stripRef.ty with
    | .ptr inner =>
      if inner.isConst then
        throw s!"cannot call '{clsCanon}::init' on pointer to const"
      if classNameOfQualType? ctx.sym inner != some clsCanon then
        throw s!"'{clsCanon}::init' first argument must be '{clsCanon} *'"
      checkClassNotAbstract ctx.sym clsCanon s!"'{clsCanon}::init'"
      let (ctorMangled, finalCtorArgs) ← resolveCtorCall chkDef ctx ci ctorArgs true
      return some {
        expr := .call [s!"{ctorMangled}__mem"] true (ptrArg.expr :: finalCtorArgs)
        ty := QualType.plain .void
      }
    | _ => throw s!"'{clsCanon}::init' first argument must be '{clsCanon} *'"
  | [] => throw s!"'{clsCanon}::init(ptr, ...)' requires target pointer argument"

private def handlePlacementDestroy (ctx : CheckCtx) (clsCanon : String) (ci : ClassInfo)
    (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  match targs with
  | [ptrArg] =>
    match ptrArg.ty.stripRef.ty with
    | .ptr inner =>
      if inner.isConst then
        throw s!"cannot call '{clsCanon}::destroy' on pointer to const"
      let some argCls := classNameOfQualType? ctx.sym inner
        | throw s!"'{clsCanon}::destroy' argument must be '{clsCanon} *'"
      if !isDerivedFrom ctx.sym argCls clsCanon then
        throw s!"'{clsCanon}::destroy' argument must be '{clsCanon} *'"
      checkClassDtorAccessible ctx clsCanon
      let some dm := ci.dtorMangledName
        | throw s!"class '{clsCanon}' has no destructor to call via 'destroy'"
      if ci.hasVirtualDtor && !ci.isFinal then
        let projPtr := projectRecvExprToBase ctx.sym ptrArg.expr argCls clsCanon true
        return some {
          expr := .arrowMethodCall projPtr (mkVirtDtorDispatchTag clsCanon) []
          ty := QualType.plain .void
        }
      else
        return some {
          expr := .call [s!"{dm}__mem"] true [ptrArg.expr]
          ty := QualType.plain .void
        }
    | _ => throw s!"'{clsCanon}::destroy' argument must be '{clsCanon} *'"
  | _ => throw s!"'{clsCanon}::destroy(ptr)' expects exactly 1 pointer argument"

private def tryResolveCallableMemberField? (chkDef : CheckExprFn) (ctx : CheckCtx)
    (recv : TypedExpr) (clsCanon meth : String) (recvIsConst isArrow : Bool)
    (targs : List TypedExpr) : Except String (Option TypedExpr) := do
  if meth == "__op_call" then return none
  let some recvCi := ctx.sym.classes.get? clsCanon | return none
  let chain := clsCanon :: recvCi.ancestors
  for depth in [:chain.length] do
    let anc := chain[depth]!
    if let some ancCi := ctx.sym.classes.get? anc then
      if let some fi := ancCi.fields.find? (fun f => f.name == meth && f.name != "__base") then
        checkMemberAccess ctx.sym ctx.enclosingClass anc fi.access s!"member '{anc}::{meth}'"
        let fIsConst := recvIsConst || fi.ty.isConst
        let fExpr := projectBaseExpr recv.expr depth meth isArrow
        if let .fnPtr retTy paramTys := fi.ty.stripRef.ty then
          return some (← checkIndirectFnPtrCall { checkCopyable := checkClassCopyableImpl } ctx
            fExpr retTy paramTys targs)
        if let some fCls := classNameOfQualType? ctx.sym fi.ty.stripRef then
          if let some fCi := ctx.sym.classes.get? fCls then
            let callCands := fCi.methods.getD "__op_call" []
            if !callCands.isEmpty then
              let fTe : TypedExpr := {
                expr := fExpr, ty := { fi.ty with isConst := fIsConst }
                isLVal := isArrow || recv.isLVal, isMemBacked := isArrow || recv.isMemBacked
              }
              let (mi, finalArgs) ← resolveMethodOverload chkDef ctx fCi "__op_call"
                callCands fIsConst false targs
              if !mi.isConst && !fTe.isLVal then
                throw s!"cannot call mutating 'operator()' on rvalue '{fCls}'"
              if !mi.isConst then ctx.checkNotFrozenExpr fTe.expr
              return some {
                expr := .methodCall fTe.expr mi.mangledName finalArgs
                ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
              }
  pure none

private def buildClassHooksAux (fuel : Nat) : ResolveHooks :=
  let chkDef : CheckExprFn :=
    match fuel with
    | 0 => checkExpr {}
    | n + 1 => checkExpr (buildClassHooksAux n)
  let resolveMethodImpl (ctx : CheckCtx) (recv : TypedExpr) (meth : String) (isArrow : Bool)
      (targs : List TypedExpr) : Except String (Option TypedExpr) := do
    if !isArrow then
      match recv.ty.stripRef.ty with
      | .optional _ | .expected _ _ | .span _ => return none
      | _ => pure ()
    let (clsCanon, recvIsConst) ←
      if isArrow then
        match recv.ty.stripRef.ty with
        | .ptr inner =>
          match classNameOfQualType? ctx.sym inner with
          | some c => pure (c, inner.isConst)
          | none => throw s!"'->{meth}(...)' requires pointer to class/struct"
        | other => throw s!"'->{meth}(...)' requires pointer type, got {repr other}"
      else
        let bVal := recv.ty.stripRef
        match classNameOfQualType? ctx.sym bVal with
        | some c => pure (c, bVal.isConst)
        | none => return none
    let some recvCi := ctx.sym.classes.get? clsCanon | return none
    if meth.startsWith "~" then
      return ← handleExplicitDtorCall ctx recv clsCanon recvCi meth recvIsConst isArrow targs
    if (meth.splitOn "::").length > 1 then
      return ← handleQualObjectMethodCall chkDef ctx recv clsCanon meth recvIsConst isArrow targs
    match lookupClassMethodsInHierarchy ctx.sym clsCanon meth with
    | none =>
      if let some hit ← tryResolveCallableMemberField? chkDef ctx recv clsCanon meth
          recvIsConst isArrow targs then
        return some hit
      if meth == "__op_call" then
        throw s!"class '{clsCanon}' has no 'operator()' member function"
      throw s!"class '{clsCanon}' has no member function '{meth}'"
    | some (declCls, declCi, cands) =>
      let (mi, finalArgs) ←
        resolveMethodOverload chkDef ctx declCi meth cands recvIsConst false targs
      if !isArrow && !mi.isConst && !mi.isStatic then
        if !recv.isLVal then
          throw s!"cannot call mutating method '{declCls}::{meth}' on rvalue"
        ctx.checkNotFrozenExpr recv.expr
      if isArrow && recv.expr == .thisExpr && !mi.isConst && !mi.isStatic then
        ctx.checkNotFrozenVar "this"
      if mi.isStatic then
        pure (some {
          expr := .call [mi.mangledName] true finalArgs
          ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
        })
      else
        let isThisCtorDtor := isArrow && recv.expr == .thisExpr && ctx.inCtorOrDtor
        let canDevirt :=
          !mi.isVirtual || recvCi.isFinal || mi.isFinal || isThisCtorDtor ||
            (!isArrow && !recv.ty.isRef)
        if canDevirt then
          if mi.isPureVirtual then
            throw (s!"cannot call pure virtual method '{declCls}::{meth}' statically " ++
              "(e.g. inside constructor or destructor)")
          let projRecv := projectRecvExprToBase ctx.sym recv.expr clsCanon declCls isArrow
          let callExpr :=
            if isArrow then CppExpr.arrowMethodCall projRecv mi.mangledName finalArgs
            else CppExpr.methodCall projRecv mi.mangledName finalArgs
          pure (some {
            expr := callExpr, ty := mi.retTy
            isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
          })
        else
          let vtag := mkVirtDispatchTag clsCanon mi.mangledName
          let callExpr :=
            if isArrow then CppExpr.arrowMethodCall recv.expr vtag finalArgs
            else CppExpr.methodCall recv.expr vtag finalArgs
          pure (some {
            expr := callExpr, ty := mi.retTy
            isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
          })
  let resolveCtorExpr (ctx : CheckCtx) (clsCanon : String) (targs : List TypedExpr) :
      Except String TypedExpr := do
    let some ci := ctx.sym.classes.get? clsCanon
      | throw s!"unknown class '{clsCanon}'"
    checkClassNotAbstract ctx.sym clsCanon s!"constructor '{clsCanon}'"
    if ci.kind == .memOnly then
      throw (s!"cannot construct temporary value of non-SROA class '{clsCanon}' " ++
        s!"(use caller-owned '{clsCanon} *' with '{clsCanon}::init(ptr, ...)')")
    checkClassDtorAccessible ctx clsCanon
    let (ctorMangled, finalArgs) ← resolveCtorCall chkDef ctx ci targs
    let helperNm := match ci.kind with
      | .regHandle _ => s!"{ctorMangled}__val"
      | .sroa _ => s!"{ctorMangled}__sroa"
      | .memOnly => s!"{ctorMangled}__mem"
    pure {
      expr := .call [helperNm] true finalArgs
      ty := QualType.plain (.structTag [clsCanon] false)
      isLVal := false, isMemBacked := false
    }
  {
    resolveUnqualIdent := fun ctx nm => do
      let some clsCanon := ctx.enclosingClass | return none
      let some ci := ctx.sym.classes.get? clsCanon | return none
      if let some (cty, val) := ci.consts.get? nm then
        return some { expr := mkConstLiteralExpr ctx.sym cty val, ty := cty, isLVal := false }
      let chain := clsCanon :: ci.ancestors
      for depth in [:chain.length] do
        let anc := chain[depth]!
        if let some ancCi := ctx.sym.classes.get? anc then
          if let some fi := ancCi.fields.find? (fun f => f.name == nm && f.name != "__base") then
            if (ctx.lookupLocal "__cpp_static_method").isSome then
              throw s!"cannot access non-static member field '{anc}::{nm}' inside static method"
            checkMemberAccess ctx.sym ctx.enclosingClass anc fi.access s!"field '{anc}::{nm}'"
            let fty := { fi.ty with isConst := ctx.thisIsConst || fi.ty.isConst }
            let thisIsMem :=
              if !ctx.thisIsConst then true
              else match ci.kind with
                | .regHandle _ => (ctx.lookupLocal "__cpp_this_mem").isSome
                | _ => true
            let expr := projectBaseExpr .thisExpr depth nm true
            return some { expr, ty := fty, isLVal := true, isMemBacked := thisIsMem }
      pure none

    resolveCall := fun ctx fnPath isG targs => do
      -- Case A & B: Qualified `Cls::static_m(...)`, `Base::super_m(...)`, `Cls::init`/`destroy`
      if fnPath.length >= 2 then
        let clsPath := fnPath.dropLast
        let methNm := fnPath.getLast!
        if let some clsCanon ← resolveClassInScope ctx.sym ctx.curNs ctx.curUsings clsPath isG then
          let some ci := ctx.sym.classes.get? clsCanon | return none
          let firstArgIsSelfPtr : Bool :=
            match targs.head? with
            | some a =>
              match a.ty.stripRef.ty with
              | .ptr inner => classNameOfQualType? ctx.sym inner == some clsCanon
              | _ => false
            | none => false
          match lookupClassMethodsInHierarchy ctx.sym clsCanon methNm with
          | none =>
            if methNm == "init" then return ← handlePlacementInit chkDef ctx clsCanon ci targs
            if methNm == "destroy" then return ← handlePlacementDestroy ctx clsCanon ci targs
            throw s!"class '{clsCanon}' has no member function '{methNm}'"
          | some (declCls, declCi, cands) =>
            let hasStatic := cands.any (·.isStatic)
            let inNonStaticDerived : Bool :=
              match ctx.enclosingClass with
              | some enc =>
                (ctx.lookupLocal "__cpp_static_method").isNone &&
                  isDerivedFrom ctx.sym enc clsCanon
              | none => false
            if !hasStatic && methNm == "init" && (!inNonStaticDerived || firstArgIsSelfPtr) then
              return ← handlePlacementInit chkDef ctx clsCanon ci targs
            if !hasStatic && methNm == "destroy" && (!inNonStaticDerived || firstArgIsSelfPtr) then
              return ← handlePlacementDestroy ctx clsCanon ci targs
            if inNonStaticDerived && !cands.all (·.isStatic) then
              let (mi, finalArgs) ←
                resolveMethodOverload chkDef ctx declCi methNm cands ctx.thisIsConst false targs
              if mi.isStatic then
                return some {
                  expr := .call [mi.mangledName] true finalArgs
                  ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
                }
              if !mi.isConst then ctx.checkNotFrozenVar "this"
              if mi.isPureVirtual then
                throw s!"cannot statically call pure virtual method '{declCls}::{methNm}'"
              return some {
                expr := .arrowMethodCall .thisExpr mi.mangledName finalArgs
                ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
              }
            else
              let (mi, finalArgs) ←
                resolveMethodOverload chkDef ctx declCi methNm cands false true targs
              return some {
                expr := .call [mi.mangledName] true finalArgs
                ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
              }
      -- Case B.5: Calling a local/parameter functor or function-pointer variable `f(args...)`
      if !isG && fnPath.length == 1 then
        let nm := fnPath.head!
        if let some lv := ctx.lookupLocal nm then
          if let .fnPtr retTy paramTys := lv.ty.stripRef.ty then
            return some (← checkIndirectFnPtrCall { checkCopyable := checkClassCopyableImpl } ctx
              (.var nm) retTy paramTys targs)
          if (classNameOfQualType? ctx.sym lv.ty.stripRef).isSome then
            let recv : TypedExpr := {
              expr := .var nm, ty := lv.ty, isLVal := lv.isLVal, isMemBacked := lv.isMemBacked
            }
            return ← resolveMethodImpl ctx recv "__op_call" false targs
          throw (s!"local variable '{nm}' is not callable " ++
            "(requires function pointer or class with 'operator()')")
      -- Case C: Temporary constructor call `Cls(args...)` / `ns::Cls(args...)`
      if let some clsCanon ← resolveClassInScope ctx.sym ctx.curNs ctx.curUsings fnPath isG then
        return some (← resolveCtorExpr ctx clsCanon targs)
      -- Case D: Unqualified member call (or callable member field) inside a class method/ctor/dtor
      if !isG && fnPath.length == 1 then
        if let some clsCanon := ctx.enclosingClass then
          let methNm := fnPath.head!
          if let some (_, declCi, cands) :=
              lookupClassMethodsInHierarchy ctx.sym clsCanon methNm then
            let inStatic := (ctx.lookupLocal "__cpp_static_method").isSome
            if inStatic || cands.all (·.isStatic) then
              let (mi, finalArgs) ←
                resolveMethodOverload chkDef ctx declCi methNm cands false true targs
              return some {
                expr := .call [mi.mangledName] true finalArgs
                ty := mi.retTy, isLVal := mi.retTy.isRef, isMemBacked := mi.retTy.isRef
              }
            else
              let thisRecv : TypedExpr := {
                expr := .thisExpr
                ty := QualType.plain
                  (.ptr { ty := .structTag [clsCanon] false, isConst := ctx.thisIsConst })
              }
              return ← resolveMethodImpl ctx thisRecv methNm true targs
          else if let some ci := ctx.sym.classes.get? clsCanon then
            let chain := clsCanon :: ci.ancestors
            for depth in [:chain.length] do
              let anc := chain[depth]!
              if let some ancCi := ctx.sym.classes.get? anc then
                if let some fi :=
                    ancCi.fields.find? (fun f => f.name == methNm && f.name != "__base") then
                  if (ctx.lookupLocal "__cpp_static_method").isSome then
                    throw (s!"cannot access non-static member field '{anc}::{methNm}' " ++
                      "inside static method")
                  checkMemberAccess ctx.sym ctx.enclosingClass anc fi.access
                    s!"field '{anc}::{methNm}'"
                  let fExpr := projectBaseExpr .thisExpr depth methNm true
                  if let .fnPtr retTy paramTys := fi.ty.stripRef.ty then
                    return some (← checkIndirectFnPtrCall
                      { checkCopyable := checkClassCopyableImpl } ctx fExpr retTy paramTys targs)
                  let fty := { fi.ty with isConst := ctx.thisIsConst || fi.ty.isConst }
                  let fieldRecv : TypedExpr := {
                    expr := fExpr, ty := fty, isLVal := true, isMemBacked := true
                  }
                  return ← resolveMethodImpl ctx fieldRecv "__op_call" false targs
      pure none

    resolveMethodCall := resolveMethodImpl

    resolveSpecialExpr := fun ctx chk e => do
      match e with
      | .ctorCall ty args =>
        let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
        let some clsCanon := classNameOfQualType? ctx.sym rty
          | throw s!"constructor call target is not a class type: {repr rty}"
        let targs ← args.mapM (chk ctx)
        pure (some (← resolveCtorExpr ctx clsCanon targs))
      | _ => pure none

    checkCopyable := checkClassCopyableImpl

    resolveSpecialStmt := fun ctx chk s => do
      let handleCtorDecl (ty : QualType) (nm : String) (args : List CppExpr) :
          Except String (Option (CppStmt × List LocalVarInfo)) := do
        let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
        if rty.isRef then
          throw s!"reference variable '{nm}' cannot use direct constructor syntax"
        match classNameOfQualType? ctx.sym rty with
        | none =>
          -- Direct scalar/fnPtr initialization `u32 x(5u);` / `Cb f(add_fn);`
          match args with
          | [a] =>
            let ta ← chk ctx a
            let ce ← coerceAssignCompat ctx.sym rty ta s!"initialization of '{nm}'"
            let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := false }
            pure (some (.decl rty nm (.expr ce), [lv]))
          | _ => throw s!"scalar variable '{nm}' direct initialization expects 1 argument"
        | some clsCanon =>
          let some ci := ctx.sym.classes.get? clsCanon
            | throw s!"unknown class '{clsCanon}'"
          checkClassNotAbstract ctx.sym clsCanon s!"local variable '{nm}'"
          checkClassDtorAccessible ctx clsCanon
          let targs ← args.mapM (chk ctx)
          let (ctorMangled, finalArgs) ← resolveCtorCall chk ctx ci targs
          let isMem := ci.kind == .memOnly
          let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := isMem }
          pure (some (.decl rty nm (.ctorArgs [.call [ctorMangled] true finalArgs]), [lv]))
      match s with
      | .ctorDecl ty nm args => handleCtorDecl ty nm args
      | .decl ty nm (.ctorArgs args) => handleCtorDecl ty nm args
      | .decl ty nm .zeroInit =>
        let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
        if rty.isRef then return none
        if let .array elem len? := rty.ty then
          let rec hasNonTrivCls : Nat → QualType → Option String
            | 0, _ => none
            | fuel + 1, qt =>
              match classNameOfQualType? ctx.sym qt with
              | some c =>
                match ctx.sym.classes.get? c with
                | some ci =>
                  if !ci.ctors.isEmpty || ci.needsDtor || ci.isPolymorphic || ci.isAbstract then
                    some c
                  else none
                | none => none
              | none =>
                match qt.ty with
                | .array inner _ => hasNonTrivCls fuel inner
                | _ => none
          if (elem.ty matches .array _ _) && (hasNonTrivCls 16 elem).isSome then
            throw s!"multidimensional local array '{nm}' of non-trivial class is unsupported"
          let some clsCanon := classNameOfQualType? ctx.sym elem | return none
          let some ci := ctx.sym.classes.get? clsCanon | return none
          checkClassNotAbstract ctx.sym clsCanon s!"local array '{nm}'"
          checkClassDtorAccessible ctx clsCanon
          let some n := len? | throw s!"local array '{nm}' requires an explicit constant length"
          if n == 0 then throw s!"local array '{nm}' length must be positive"
          if !ci.ctors.isEmpty then
            let hasZeroCtor := ci.ctors.any fun c =>
              !c.isDeleted && c.params.all (·.defaultVal.isSome)
            if !hasZeroCtor then
              throw s!"no matching default constructor for '{clsCanon}' in local array '{nm}'"
            let (ctorMangled, defArgs) ← resolveCtorCall chk ctx ci []
            let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := true }
            return some (.decl rty nm (.ctorArgs [.call [ctorMangled] true defArgs]), [lv])
          else if ci.hasUserDtor then
            throw (s!"RAII local array '{nm}' of class '{clsCanon}' cannot be uninitialized " ++
              "(declare a default constructor)")
          else if ci.hasSubobjDtor || ci.isPolymorphic then
            let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := true }
            return some (.decl rty nm (.ctorArgs [.call [s!"{clsCanon}__ctor"] true []]), [lv])
          else
            return none
        let some clsCanon := classNameOfQualType? ctx.sym rty | return none
        let some ci := ctx.sym.classes.get? clsCanon | return none
        checkClassNotAbstract ctx.sym clsCanon s!"local variable '{nm}'"
        checkClassDtorAccessible ctx clsCanon
        let isMem := ci.kind == .memOnly
        if !ci.ctors.isEmpty then
          let hasZeroCtor := ci.ctors.any fun c =>
            !c.isDeleted && c.params.all (·.defaultVal.isSome)
          if !hasZeroCtor then
            if ci.needsDtor then
              throw (s!"RAII local variable '{nm}' of class '{clsCanon}' cannot be " ++
                "uninitialized (no matching default constructor)")
            else
              throw s!"no matching default constructor for '{clsCanon}' when declaring '{nm}'"
          let (ctorMangled, defArgs) ← resolveCtorCall chk ctx ci []
          let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := isMem }
          pure (some (.decl rty nm (.ctorArgs [.call [ctorMangled] true defArgs]), [lv]))
        else if ci.hasUserDtor then
          throw (s!"RAII local variable '{nm}' of class '{clsCanon}' cannot be uninitialized " ++
            "(declare a constructor)")
        else if ci.hasSubobjDtor || ci.isPolymorphic then
          let lv : LocalVarInfo := { name := nm, ty := rty, isLVal := true, isMemBacked := isMem }
          pure (some (.decl rty nm (.ctorArgs [.call [s!"{clsCanon}__ctor"] true []]), [lv]))
        else
          pure none
      | .decl ty nm (.expr _) =>
        let rty ← resolveTypeInScope ctx.sym ctx.curNs ctx.curUsings ty
        if !rty.isRef then
          if let some clsCanon := classNameOfQualType? ctx.sym rty then
            checkClassNotAbstract ctx.sym clsCanon s!"local variable '{nm}'"
        pure none
      | _ => pure none
  }

/-- PR-CPP-2 `ResolveHooks` for classes, static/const/mut methods, visibility, constructors,
unqualified member lookup, and non-copyable RAII checks. -/
def classHooks : ResolveHooks := buildClassHooksAux 8

private partial def stmtHasThisExpr : CppStmt → Bool
  | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .usingStmt _ => false
  | .block ss => ss.any stmtHasThisExpr
  | .decl _ _ (.expr e) | .autoDecl _ _ e | .structBindDecl _ _ _ e => exprHasThis e
  | .decl _ _ .zeroInit => false
  | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .retStmt es => es.any exprHasThis
  | .assign lv _ e => lvalHasThis lv || exprHasThis e
  | .incDec lv _ => lvalHasThis lv
  | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
  | .staticAssertStmt e _ | .tryStmt _ _ e | .tryVoidStmt e => exprHasThis e
  | .callStmt tgts _ _ args =>
    args.any exprHasThis || tgts.any fun | .lval lv => lvalHasThis lv | _ => false
  | .ifStmt c t e? | .ifConstexprStmt c t e? =>
    exprHasThis c || stmtHasThisExpr t || (e?.map stmtHasThisExpr |>.getD false)
  | .whileStmt c b | .doWhileStmt b c => exprHasThis c || stmtHasThisExpr b
  | .forStmt i? c? st? b =>
    (i?.map stmtHasThisExpr |>.getD false) || (c?.map exprHasThis |>.getD false) ||
    (st?.map stmtHasThisExpr |>.getD false) || stmtHasThisExpr b
  | .rangeFor _ _ r b => exprHasThis r || stmtHasThisExpr b
  | .switchStmt sc arms =>
    exprHasThis sc || arms.any fun a => a.vals.any exprHasThis || a.body.any stmtHasThisExpr
  | .labelStmt _ s => stmtHasThisExpr s
where
  exprHasThis : CppExpr → Bool
    | .thisExpr => true
    | .cast _ e | .staticCast _ e | .reinterpretCast _ e | .sizeofExpr e
    | .unary _ e | .field e _ | .arrow e _ | .optSome _ e | .stdMove e => exprHasThis e
    | .binary _ l r | .index l r | .spanMake _ l r => exprHasThis l || exprHasThis r
    | .ternary c t f => exprHasThis c || exprHasThis t || exprHasThis f
    | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as => as.any exprHasThis
    | .methodCall o _ as | .arrowMethodCall o _ as | .callExpr o as =>
      exprHasThis o || as.any exprHasThis
    | .expOk _ _ (some e) | .expErr _ _ e => exprHasThis e
    | _ => false
  lvalHasThis : CppLVal → Bool
    | .var _ => false
    | .deref p | .arrow p _ | .exprDot p _ => exprHasThis p
    | .index a i => exprHasThis a || exprHasThis i
    | .dot b _ => lvalHasThis b

private def checkSigNoDtorByVal (sym : SymbolTable) (fnDesc : String) (params : List ParamDecl)
    (retTy : QualType) : Except String Unit := do
  let dummyCtx : CheckCtx := { sym }
  for p in params do
    if !p.ty.isAnyRef then
      if let some cls := classNameOfQualType? sym p.ty then
        checkClassNotAbstract sym cls s!"parameter '{p.name.getD "_"}' of '{fnDesc}'"
      checkClassCopyableImpl dummyCtx p.ty
      if let some cls := classNameOfQualType? sym p.ty then
        if let some ci := sym.classes.get? cls then
          let okByVal := (ci.kind matches .regHandle _) ||
            ((ci.kind matches .sroa _) &&
              (ci.hasMoveCtor || ci.isLambdaClosure || ci.methods.contains "__op_call"))
          if !okByVal then
            throw (s!"parameter '{p.name.getD "_"}' of '{fnDesc}' cannot pass >8B class " ++
              s!"'{cls}' by value (use 'const {cls} &' or '{cls} &')")
  if !retTy.isAnyRef then
    if let some cls := classNameOfQualType? sym retTy then
      checkClassNotAbstract sym cls s!"return type of '{fnDesc}'"
    checkClassCopyableImpl dummyCtx retTy
    if let some cls := classNameOfQualType? sym retTy then
      if let some ci := sym.classes.get? cls then
        if ci.kind == .memOnly then
          throw (s!"function '{fnDesc}' cannot return non-SROA class '{cls}' by value")

private def mkMethodInitLocals (sym : SymbolTable) (fnDesc : String) (params : List ParamDecl)
    (isStatic : Bool) (methInfo? : Option (ClassInfo × MethodInfo) := none) :
    Except String (List LocalVarInfo) := do
  let mut locs : List LocalVarInfo := []
  if isStatic then
    locs := { name := "__cpp_static_method", ty := QualType.plain .void, isLVal := false } :: locs
  if let some (ci, mi) := methInfo? then
    if !isStatic && methodUsesMemThis sym ci mi then
      locs := { name := "__cpp_this_mem", ty := QualType.plain .void, isLVal := false } :: locs
  for idx in [:params.length] do
    let p := params[idx]!
    let some pnm := p.name
      | throw s!"definition of '{fnDesc}' requires named parameters"
    let isMem := match p.ty.ty with
      | .ref inner =>
        match methInfo? with
        | some (_, mi) =>
          let fullIdx := if isStatic then idx else idx + 1
          fnParamRefAbiAt sym mi.mangledName fullIdx inner == .memPtr
        | none => refAbiOf sym inner.isConst false inner.ty == .memPtr
      | _ => false
    let lv : LocalVarInfo := {
      name := pnm, ty := p.ty, isLVal := true, isMemBacked := isMem, isParam := true
    }
    locs := lv :: locs
  pure locs

/-- Check and resolve all class method, constructor (including member-initializer lists and
in-class field defaults), and destructor bodies using `hooks`. -/
def checkClassBodies (hooks : ResolveHooks) (sym : SymbolTable) (unit : CppUnit) :
    Except String CppUnit := do
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      checkSigNoDtorByVal sym fd.name fd.params fd.retTy
      pure d
    | .classDecl cd => do
      if cd.isForwardDecl then return d
      let some ci := sym.classes.get? cd.name
        | throw s!"unknown class '{cd.name}' in checkClassBodies"
      let us := clsScopeUsings sym ci
      -- Check in-class field default expressions
      let fieldDefs' ← cd.fieldDefaults.mapM fun (fnm, defE) => do
        let ctxDef : CheckCtx := {
          sym, curNs := ci.nsPath, curUsings := us
          enclosingClass := some ci.canonName, thisIsConst := false, retTy := QualType.plain .void
        }
        let te ← checkExpr hooks ctxDef defE
        let ce ← match ci.fields.find? (·.name == fnm) with
          | some fi =>
            coerceAssignCompat sym fi.ty te s!"default initializer for '{cd.name}::{fnm}'"
          | none => pure te.expr
        pure (fnm, ce)
      -- Check methods
      let methods' ← cd.methods.mapM fun m => do
        checkSigNoDtorByVal sym s!"{cd.name}::{m.name}" m.params m.retTy
        match m.body with
        | none => pure m
        | some body =>
          if m.isStatic && body.any stmtHasThisExpr then
            throw s!"'this' cannot be used inside static method '{cd.name}::{m.name}'"
          let sameP (ps1 ps2 : List ParamDecl) : Bool :=
            ps1.length == ps2.length &&
            (ps1.zip ps2).all fun (a, b) =>
              { a.ty with isConst := false } == { b.ty with isConst := false }
          let mi? := (ci.methods.getD m.name []).find? fun mi =>
            mi.isConst == m.isConst && mi.isStatic == m.isStatic && sameP mi.params m.params
          let initLocs ← mkMethodInitLocals sym s!"{cd.name}::{m.name}" m.params m.isStatic
            (mi?.map (ci, ·))
          let ctx : CheckCtx := {
            sym, curNs := ci.nsPath, curUsings := us
            enclosingClass := some ci.canonName, thisIsConst := m.isConst
            retTy := m.retTy, locals := initLocs
          }
          let (body', _) ← checkStmtList hooks ctx body
          pure { m with body := some body' }
      -- Check constructors + base/member initializer lists
      if cd.ctors.isEmpty then
        if let some baseCanon := ci.baseClass then
          if let some baseCi := sym.classes.get? baseCanon then
            let ctxChk : CheckCtx := {
              sym, curNs := ci.nsPath, curUsings := us
              enclosingClass := some ci.canonName, thisIsConst := false, inCtorOrDtor := true
            }
            if !baseCi.ctors.isEmpty then
              let _ ← resolveCtorCall (checkExpr hooks) ctxChk baseCi []
      let ctors' ← cd.ctors.mapM fun c => do
        if c.isDeleted then return c
        checkSigNoDtorByVal sym s!"{cd.name}::{cd.name}" c.params (QualType.plain .void)
        match c.body with
        | none => pure c
        | some body =>
          let initLocs ← mkMethodInitLocals sym s!"{cd.name}::{cd.name}" c.params false
          let ctx : CheckCtx := {
            sym, curNs := ci.nsPath, curUsings := us
            enclosingClass := some ci.canonName, thisIsConst := false, inCtorOrDtor := true
            retTy := QualType.plain .void, locals := initLocs
          }
          let mut seenInits : Std.HashSet String := {}
          let mut inits' : List MemberInit := []
          for mi in c.inits do
            let isBaseInit : Bool ←
              match ci.baseClass with
              | none => pure false
              | some baseCanon =>
                let baseRaw := (sym.classes.get? baseCanon).map (·.rawName) |>.getD ""
                if mi.fieldName == baseRaw || mi.fieldName == baseCanon then
                  pure true
                else
                  let (bIsG, bParts) := splitQualRaw mi.fieldName
                  match ← resolveClassInScope sym ci.nsPath us bParts bIsG with
                  | some cRes => pure (cRes == baseCanon)
                  | none => pure false
            let effFieldName := if isBaseInit then "__base" else mi.fieldName
            if seenInits.contains effFieldName then
              if isBaseInit then
                throw s!"duplicate base class initializer in '{cd.name}' constructor"
              else
                throw s!"duplicate member initializer '{mi.fieldName}' in '{cd.name}' constructor"
            seenInits := seenInits.insert effFieldName
            let some fi := ci.fields.find? (·.name == effFieldName)
              | throw (s!"unknown member '{mi.fieldName}' in constructor " ++
                  s!"initializer list of '{cd.name}'")
            let targs ← mi.args.mapM (checkExpr hooks ctx)
            match nonUnionClassOfQualType? sym fi.ty with
            | some subCls =>
              let some subCi := sym.classes.get? subCls
                | throw s!"unknown member class '{subCls}'"
              -- Allow direct copy-init `m_sub(existing)` if copyable and no explicit user copy ctor
              let copyOk := !isBaseInit && (match targs with
                | [a] => classNameOfQualType? sym a.ty.stripRef == some subCls &&
                         !subCi.needsDtor && !subCi.isMoveOnly &&
                         !subCi.ctors.any (fun c => isCopyCtorSig subCls c.params)
                | _ => false)
              if copyOk then
                inits' := inits' ++ [{ fieldName := effFieldName, args := [targs.head!.expr] }]
              else
                let (subCtorMangled, finalArgs) ← resolveCtorCall (checkExpr hooks) ctx subCi targs
                inits' := inits' ++ [{
                  fieldName := effFieldName
                  args := [.call [subCtorMangled] true finalArgs]
                }]
            | none =>
              match targs with
              | [] =>
                inits' := inits' ++ [{
                  fieldName := effFieldName, args := [zeroExprForQualType sym fi.ty]
                }]
              | [a] =>
                let ce ← coerceAssignCompat sym fi.ty a
                  s!"member initializer '{mi.fieldName}' of '{cd.name}'"
                inits' := inits' ++ [{ fieldName := effFieldName, args := [ce] }]
              | _ =>
                throw (s!"scalar member initializer '{mi.fieldName}' in '{cd.name}' expects " ++
                  s!"at most 1 argument, got {targs.length}")
          if let some baseCanon := ci.baseClass then
            if !seenInits.contains "__base" then
              seenInits := seenInits.insert "__base"
              if let some baseCi := sym.classes.get? baseCanon then
                if !baseCi.ctors.isEmpty || baseCi.needsDtor || baseCi.isPolymorphic then
                  let (baseDefCtor, defArgs) ← resolveCtorCall (checkExpr hooks) ctx baseCi []
                  inits' := {
                    fieldName := "__base", args := [.call [baseDefCtor] true defArgs]
                  } :: inits'
          for fi in ci.fields do
            if !seenInits.contains fi.name then
              if let some subCls := nonUnionClassOfQualType? sym fi.ty then
                if let some subCi := sym.classes.get? subCls then
                  if !subCi.ctors.isEmpty || subCi.needsDtor then
                    let (subCtorMangled, finalArgs) ← resolveCtorCall (checkExpr hooks) ctx subCi []
                    inits' := inits' ++
                      [{ fieldName := fi.name, args := [.call [subCtorMangled] true finalArgs] }]
          let (body', _) ← checkStmtList hooks ctx body
          pure { c with inits := inits', body := some body' }
      -- Check destructor (or synthesize empty shell when `needsDtor` is true)
      let dtor' ← match cd.dtor with
        | some dt =>
          match dt.body with
          | none => pure (some dt)
          | some body =>
            let ctx : CheckCtx := {
              sym, curNs := ci.nsPath, curUsings := us
              enclosingClass := some ci.canonName, thisIsConst := false, inCtorOrDtor := true
              retTy := QualType.plain .void, locals := []
            }
            let (body', _) ← checkStmtList hooks ctx body
            pure (some { dt with body := some body' })
        | none =>
          if ci.hasSubobjDtor || ci.hasVirtualDtor then
            pure (some { className := cd.name, body := some [], isInline := true })
          else pure none
      pure (.classDecl {
        cd with fieldDefaults := fieldDefs', methods := methods', ctors := ctors', dtor := dtor'
      })
    | other => pure other
  pure { decls := decls' }

/-! ## Pass 4: Deterministic Lexical-Scope RAII Destructor Insertion (`insertRaiiDtors`) -/

private structure LiveObj : Type where
  origName : String
  varName : String
  className : String
  dtorMangled : String
  arrayLen? : Option Nat := none
  deriving Repr, BEq, Inhabited

private inductive FrameKind : Type
  | fnBody
  | block
  | forInit
  | loopBody
  | switchBody
  deriving Repr, BEq, Inhabited

private structure ScopeFrame : Type where
  kind : FrameKind
  path : List Nat
  objs : List LiveObj := []
  deriving Repr, BEq, Inhabited

private structure LabelLoc : Type where
  path : List Nat
  raiiCount : Nat
  deriving Repr, BEq, Inhabited

private def isRaiiDecl (sym : SymbolTable) (ty : QualType) :
    Option (String × String × Option Nat) :=
  if ty.isAnyRef then none
  else match classNameOfQualType? sym ty with
  | some cls =>
    match sym.classes.get? cls with
    | some ci => ci.dtorMangledName.map fun dm => (cls, dm, none)
    | none => none
  | none =>
    match ty.ty with
    | .array elem (some n) =>
      match classNameOfQualType? sym elem with
      | some cls =>
        match sym.classes.get? cls with
        | some ci => ci.dtorMangledName.map fun dm => (cls, dm, some n)
        | none => none
      | none => none
    | _ => none

private def isManagedRaiiDecl (sym : SymbolTable) (ty : QualType) (nm : String) :
    Option (String × String × Option Nat) :=
  if nm.startsWith "__cpp_rtmp_" || nm.endsWith "__mvin" then none
  else isRaiiDecl sym ty

private def isPrefixList (pfx xs : List Nat) : Bool :=
  pfx.length ≤ xs.length && xs.take pfx.length == pfx

/-- Static pre-scan recording `(scopePath, raiiCount)` for every label in a function body,
using the exact same deterministic child-index tree as `raiiStmtList`. -/
private partial def scanLabelsList (sym : SymbolTable) (curPath : List Nat)
    (stmts : List CppStmt) (lbls : Std.HashMap String LabelLoc)
    (initRaiiCnt : Nat := 0) :
    Except String (Std.HashMap String LabelLoc) := do
  let mut curLbls := lbls
  let mut raiiCnt : Nat := initRaiiCnt
  for i in [:stmts.length] do
    let (nextLbls, delta) ← scanLabelsStmt sym curPath i raiiCnt stmts[i]! curLbls
    curLbls := nextLbls
    raiiCnt := raiiCnt + delta
  pure curLbls
where
  scanLabelsBody (sym : SymbolTable) (bodyPath : List Nat) (body : CppStmt)
      (lbls : Std.HashMap String LabelLoc) : Except String (Std.HashMap String LabelLoc) :=
    match body with
    | .block ss => scanLabelsList sym bodyPath ss lbls
    | s => scanLabelsList sym bodyPath [s] lbls

  scanLabelsStmt (sym : SymbolTable) (curPath : List Nat) (idx : Nat) (raiiCnt : Nat)
      (s : CppStmt) (lbls : Std.HashMap String LabelLoc) :
      Except String (Std.HashMap String LabelLoc × Nat) := do
    match s with
    | .decl ty nm _ =>
      let delta := if (isManagedRaiiDecl sym ty nm).isSome then 1 else 0
      pure (lbls, delta)
    | .block ss =>
      let lbls' ← scanLabelsList sym (curPath ++ [idx]) ss lbls
      pure (lbls', 0)
    | .ifStmt _ t e? =>
      let lbls1 ← scanLabelsBody sym (curPath ++ [idx, 0]) t lbls
      let lbls2 ← match e? with
        | some e => scanLabelsBody sym (curPath ++ [idx, 1]) e lbls1
        | none => pure lbls1
      pure (lbls2, 0)
    | .whileStmt _ b | .doWhileStmt b _ =>
      let lbls' ← scanLabelsBody sym (curPath ++ [idx]) b lbls
      pure (lbls', 0)
    | .forStmt init? _ _ b =>
      let initPath := curPath ++ [idx]
      let lbls1 ← match init? with
        | some (.block ss) => scanLabelsList sym initPath ss lbls
        | some initS => scanLabelsList sym initPath [initS] lbls
        | none => pure lbls
      let lbls2 ← scanLabelsBody sym (initPath ++ [0]) b lbls1
      pure (lbls2, 0)
    | .switchStmt _ arms =>
      let swPath := curPath ++ [idx]
      let mut cur := lbls
      for k in [:arms.length] do
        cur ← scanLabelsList sym (swPath ++ [k]) arms[k]!.body cur
      pure (cur, 0)
    | .labelStmt lbl inner =>
      if lbls.contains lbl then
        throw s!"duplicate label '{lbl}'"
      let lbls1 := lbls.insert lbl { path := curPath, raiiCount := raiiCnt }
      scanLabelsStmt sym curPath idx raiiCnt inner lbls1
    | _ => pure (lbls, 0)

/-- Alpha-rename local variable references using `ren` (used when an inner local shadows an
active outer RAII object name). -/
private partial def renameExpr (ren : Std.HashMap String String) (e : CppExpr) : CppExpr :=
  if ren.isEmpty then e
  else match e with
  | .var nm => .var (ren.getD nm nm)
  | .cast ty s => .cast ty (renameExpr ren s)
  | .staticCast ty s => .staticCast ty (renameExpr ren s)
  | .reinterpretCast ty s => .reinterpretCast ty (renameExpr ren s)
  | .sizeofExpr s => .sizeofExpr (renameExpr ren s)
  | .unary op s => .unary op (renameExpr ren s)
  | .binary op l r => .binary op (renameExpr ren l) (renameExpr ren r)
  | .ternary c t f => .ternary (renameExpr ren c) (renameExpr ren t) (renameExpr ren f)
  | .field b f => .field (renameExpr ren b) f
  | .arrow p f => .arrow (renameExpr ren p) f
  | .index a i => .index (renameExpr ren a) (renameExpr ren i)
  | .call fn isG as => .call fn isG (as.map (renameExpr ren))
  | .methodCall o m as => .methodCall (renameExpr ren o) m (as.map (renameExpr ren))
  | .arrowMethodCall p m as => .arrowMethodCall (renameExpr ren p) m (as.map (renameExpr ren))
  | .ctorCall ty as => .ctorCall ty (as.map (renameExpr ren))
  | .stdMove s => .stdMove (renameExpr ren s)
  | .stdCall fn ts as => .stdCall fn ts (as.map (renameExpr ren))
  | .optSome t v => .optSome t (renameExpr ren v)
  | .expOk t1 t2 v? => .expOk t1 t2 (v?.map (renameExpr ren))
  | .expErr t1 t2 v => .expErr t1 t2 (renameExpr ren v)
  | .spanMake t p l => .spanMake t (renameExpr ren p) (renameExpr ren l)
  | .tupleLit es => .tupleLit (es.map (renameExpr ren))
  | other => other

private partial def renameLVal (ren : Std.HashMap String String) (lv : CppLVal) : CppLVal :=
  if ren.isEmpty then lv
  else match lv with
  | .var nm => .var (ren.getD nm nm)
  | .deref p => .deref (renameExpr ren p)
  | .arrow p f => .arrow (renameExpr ren p) f
  | .index a i => .index (renameExpr ren a) (renameExpr ren i)
  | .dot b f => .dot (renameLVal ren b) f
  | .exprDot b f => .exprDot (renameExpr ren b) f

private structure RaiiState : Type where
  freshId : Nat := 0
  deriving Inhabited

private abbrev RaiiM := StateT RaiiState (Except String)

private def freshRaiiId : RaiiM Nat := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure st.freshId

private def emitDtorCalls (objs : List LiveObj) : List CppStmt :=
  objs.map fun o =>
    match o.arrayLen? with
    | none => CppStmt.exprStmt (.methodCall (.var o.varName) o.dtorMangled [])
    | some n =>
      let idxNm := s!"__cpp_da_{o.varName}"
      let idxTy := QualType.plain CppType.u64
      let initS := CppStmt.decl idxTy idxNm (.expr (.intLit (Int.ofNat n) .ull true))
      let condE := CppExpr.binary .gt (.var idxNm) (.intLit 0 .ull true)
      let decS := CppStmt.assign (.var idxNm) (some .sub) (.intLit 1 .ull true)
      let elemE := CppExpr.index (.var o.varName) (.var idxNm)
      let callS := CppStmt.exprStmt (.methodCall elemE o.dtorMangled [])
      CppStmt.block [initS, .whileStmt condE (.block [decS, callS])]

private def isPureLiteralExpr : CppExpr → Bool
  | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr => true
  | _ => false

private def isLiveRaiiName (stack : List ScopeFrame) (nm : String) : Bool :=
  stack.any fun fr => fr.objs.any fun o => o.origName == nm || o.varName == nm

private def collectAllLive (stack : List ScopeFrame) : List LiveObj :=
  stack.foldl (fun acc fr => acc ++ fr.objs) []

private def collectBreakLive (stack : List ScopeFrame) : Except String (List LiveObj) :=
  let rec go (rem : List ScopeFrame) (acc : List LiveObj) : Except String (List LiveObj) :=
    match rem with
    | [] => throw "'break' statement not within a loop or switch"
    | fr :: rest =>
      match fr.kind with
      | .switchBody | .loopBody => pure (acc ++ fr.objs)
      | .block => go rest (acc ++ fr.objs)
      | .forInit | .fnBody => throw "'break' statement not within a loop or switch"
  go stack []

private def collectContinueLive (stack : List ScopeFrame) : Except String (List LiveObj) :=
  let rec go (rem : List ScopeFrame) (acc : List LiveObj) : Except String (List LiveObj) :=
    match rem with
    | [] => throw "'continue' statement not within a loop"
    | fr :: rest =>
      match fr.kind with
      | .loopBody => pure (acc ++ fr.objs)
      | .block | .switchBody => go rest (acc ++ fr.objs)
      | .forInit | .fnBody => throw "'continue' statement not within a loop"
  go stack []

private def collectGotoLive (lbl : String) (tgt : LabelLoc) (stack : List ScopeFrame) :
    Except String (List LiveObj) := do
  let some top := stack.head? | throw "internal error: empty scope stack"
  if !isPrefixList tgt.path top.path then
    throw (s!"goto '{lbl}' cannot jump into a nested or sibling scope " ++
      "(would bypass scope/RAII initialization)")
  let rec go (rem : List ScopeFrame) (acc : List LiveObj) : Except String (List LiveObj) :=
    match rem with
    | [] => throw s!"goto '{lbl}' target scope not found in enclosing frames"
    | fr :: rest =>
      if fr.path == tgt.path then
        if tgt.raiiCount > fr.objs.length then
          throw s!"goto '{lbl}' bypasses initialization of RAII variable"
        else
          let dropCnt := fr.objs.length - tgt.raiiCount
          pure (acc ++ fr.objs.take dropCnt)
      else
        go rest (acc ++ fr.objs)
  go stack []

private def checkSwitchArmDirectRaii (sym : SymbolTable) (stmts : List CppStmt) :
    Except String Unit := do
  for s in stmts do
    let rec checkOne : CppStmt → Except String Unit
      | .decl ty nm _ =>
        if (isRaiiDecl sym ty).isSome then
          throw (s!"RAII variable '{nm}' declared directly inside 'switch' case arm " ++
            "must be enclosed in a '{ ... }' block (jump would bypass initialization)")
        else pure ()
      | .labelStmt _ inner => checkOne inner
      | _ => pure ()
    checkOne s

private partial def raiiStmtList (sym : SymbolTable) (retTy : QualType)
    (lbls : Std.HashMap String LabelLoc) (stack : List ScopeFrame)
    (ren : Std.HashMap String String) (stmts : List CppStmt) :
    RaiiM (List CppStmt × List ScopeFrame × Std.HashMap String String) := do
  let mut curStack := stack
  let mut curRen := ren
  let mut out : List CppStmt := []
  for i in [:stmts.length] do
    let (s', nextStack, nextRen) ← raiiStmt sym retTy lbls curStack curRen i stmts[i]!
    curStack := nextStack
    curRen := nextRen
    out := out ++ [s']
  pure (out, curStack, curRen)
where
  pushFrame (kind : FrameKind) (path : List Nat) (stack : List ScopeFrame) : List ScopeFrame :=
    { kind, path, objs := [] } :: stack

  raiiScopedBody (sym : SymbolTable) (retTy : QualType) (lbls : Std.HashMap String LabelLoc)
      (stack : List ScopeFrame) (ren : Std.HashMap String String)
      (kind : FrameKind) (bodyPath : List Nat) (body : CppStmt) : RaiiM CppStmt := do
    let ss := match body with | .block xs => xs | s => [s]
    let (ss', stAfter, _) ← raiiStmtList sym retTy lbls (pushFrame kind bodyPath stack) ren ss
    let topObjs := (stAfter.head?.map (·.objs)).getD []
    let finalStmts :=
      if !topObjs.isEmpty && cppBlockMayFallThrough ss' then ss' ++ emitDtorCalls topObjs
      else ss'
    match body with
    | .block _ => pure (.block finalStmts)
    | _ =>
      match finalStmts with
      | [one] => pure one
      | _ => pure (.block finalStmts)

  raiiStmt (sym : SymbolTable) (retTy : QualType) (lbls : Std.HashMap String LabelLoc)
      (stack : List ScopeFrame) (ren : Std.HashMap String String) (idx : Nat) (s : CppStmt) :
      RaiiM (CppStmt × List ScopeFrame × Std.HashMap String String) := do
    let curPath := (stack.head?.map (·.path)).getD []
    match s with
    | .empty | .usingStmt _ => pure (s, stack, ren)
    | .block ss =>
      let b' ← raiiScopedBody sym retTy lbls stack ren .block (curPath ++ [idx]) (.block ss)
      pure (b', stack, ren)
    | .decl ty nm init =>
      let init' := match init with
        | .expr e => CppInitVal.expr (renameExpr ren e)
        | .zeroInit => .zeroInit
        | .ctorArgs es => .ctorArgs (es.map (renameExpr ren))
      let (nm', nextRen) ←
        if isLiveRaiiName stack nm then
          let fid ← freshRaiiId
          let fresh := s!"{nm}__s{fid}"
          pure (fresh, ren.insert nm fresh)
        else
          pure (nm, ren.erase nm)
      let nextStack := match isManagedRaiiDecl sym ty nm, stack with
        | some (cls, dm, arrLen?), fr :: rest =>
          let obj : LiveObj := {
            origName := nm, varName := nm', className := cls
            dtorMangled := dm, arrayLen? := arrLen?
          }
          { fr with objs := obj :: fr.objs } :: rest
        | _, _ => stack
      pure (.decl ty nm' init', nextStack, nextRen)
    | .assign lv op? rhs =>
      pure (.assign (renameLVal ren lv) op? (renameExpr ren rhs), stack, ren)
    | .incDec lv isInc =>
      pure (.incDec (renameLVal ren lv) isInc, stack, ren)
    | .exprStmt e =>
      pure (.exprStmt (renameExpr ren e), stack, ren)
    | .callStmt tgts fn isG args =>
      let args' := args.map (renameExpr ren)
      let mut nextRen := ren
      let mut tgts' : List CppCallTarget := []
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .lval lv => tgts' := tgts' ++ [.lval (renameLVal ren lv)]
        | .decl dty nm =>
          if isLiveRaiiName stack nm then
            let fid ← freshRaiiId
            let fresh := s!"{nm}__s{fid}"
            nextRen := nextRen.insert nm fresh
            tgts' := tgts' ++ [.decl dty fresh]
          else
            nextRen := nextRen.erase nm
            tgts' := tgts' ++ [.decl dty nm]
      pure (.callStmt tgts' fn isG args', stack, nextRen)
    | .ifStmt c t e? =>
      let c' := renameExpr ren c
      let t' ← raiiScopedBody sym retTy lbls stack ren .block (curPath ++ [idx, 0]) t
      let e'? ← e?.mapM fun e =>
        raiiScopedBody sym retTy lbls stack ren .block (curPath ++ [idx, 1]) e
      pure (.ifStmt c' t' e'?, stack, ren)
    | .whileStmt c b =>
      let c' := renameExpr ren c
      let b' ← raiiScopedBody sym retTy lbls stack ren .loopBody (curPath ++ [idx]) b
      pure (.whileStmt c' b', stack, ren)
    | .doWhileStmt b c =>
      let b' ← raiiScopedBody sym retTy lbls stack ren .loopBody (curPath ++ [idx]) b
      let c' := renameExpr ren c
      pure (.doWhileStmt b' c', stack, ren)
    | .forStmt init? c? st? b =>
      let initPath := curPath ++ [idx]
      let initStack0 := pushFrame .forInit initPath stack
      let (initStmts, initStack1, forRen) ← match init? with
        | none => pure ([], initStack0, ren)
        | some (.block ss) => raiiStmtList sym retTy lbls initStack0 ren ss
        | some initS => raiiStmtList sym retTy lbls initStack0 ren [initS]
      let c'? := c?.map (renameExpr forRen)
      let st'? ← match st? with
        | none => pure none
        | some st =>
          let (st', _, _) ← raiiStmt sym retTy lbls initStack1 forRen 0 st
          pure (some st')
      let b' ← raiiScopedBody sym retTy lbls initStack1 forRen .loopBody (initPath ++ [0]) b
      let initObjs := (initStack1.head?.map (·.objs)).getD []
      if initObjs.isEmpty then
        let initOut? := match initStmts with | [] => none | [x] => some x | xs => some (.block xs)
        pure (.forStmt initOut? c'? st'? b', stack, ren)
      else
        let loopStmt := CppStmt.forStmt none c'? st'? b'
        let tailDtors :=
          if cppStmtMayFallThrough loopStmt then emitDtorCalls initObjs else []
        pure (.block (initStmts ++ [loopStmt] ++ tailDtors), stack, ren)
    | .switchStmt scrut arms =>
      let scrut' := renameExpr ren scrut
      let swPath := curPath ++ [idx]
      let swStack := pushFrame .switchBody swPath stack
      let mut arms' : List CppSwitchArm := []
      for k in [:arms.length] do
        let arm := arms[k]!
        MonadExcept.ofExcept (checkSwitchArmDirectRaii sym arm.body)
        let armStack := pushFrame .block (swPath ++ [k]) swStack
        let (body', _, _) ← raiiStmtList sym retTy lbls armStack ren arm.body
        arms' := arms' ++ [{ arm with body := body' }]
      pure (.switchStmt scrut' arms', stack, ren)
    | .breakStmt =>
      let objs ← MonadExcept.ofExcept (collectBreakLive stack)
      if objs.isEmpty then pure (.breakStmt, stack, ren)
      else pure (.block (emitDtorCalls objs ++ [.breakStmt]), stack, ren)
    | .continueStmt =>
      let objs ← MonadExcept.ofExcept (collectContinueLive stack)
      if objs.isEmpty then pure (.continueStmt, stack, ren)
      else pure (.block (emitDtorCalls objs ++ [.continueStmt]), stack, ren)
    | .retStmt vals =>
      let vals' := vals.map (renameExpr ren)
      let allLive := collectAllLive stack
      if allLive.isEmpty then
        pure (.retStmt vals', stack, ren)
      else if vals'.isEmpty then
        pure (.block (emitDtorCalls allLive ++ [.retStmt []]), stack, ren)
      else
        match retTy.ty, vals' with
        | .tuple ts, vs =>
          let mut pre : List CppStmt := []
          let mut retVars : List CppExpr := []
          for (t, v) in ts.zip vs do
            if isPureLiteralExpr v then
              retVars := retVars ++ [v]
            else
              let fid ← freshRaiiId
              let tmp := s!"__cpp_ret_{fid}"
              pre := pre ++ [.decl t tmp (.expr v)]
              retVars := retVars ++ [.var tmp]
          pure (.block (pre ++ emitDtorCalls allLive ++ [.retStmt retVars]), stack, ren)
        | _, [v] =>
          if isPureLiteralExpr v then
            pure (.block (emitDtorCalls allLive ++ [.retStmt [v]]), stack, ren)
          else
            let fid ← freshRaiiId
            let tmp := s!"__cpp_ret_{fid}"
            pure (.block ([.decl retTy tmp (.expr v)] ++
              emitDtorCalls allLive ++ [.retStmt [.var tmp]]), stack, ren)
        | _, _ =>
          pure (.block (emitDtorCalls allLive ++ [.retStmt vals']), stack, ren)
    | .gotoStmt lbl =>
      let some tgt := lbls.get? lbl
        | throw s!"unknown goto label '{lbl}'"
      let objs ← MonadExcept.ofExcept (collectGotoLive lbl tgt stack)
      if objs.isEmpty then pure (.gotoStmt lbl, stack, ren)
      else pure (.block (emitDtorCalls objs ++ [.gotoStmt lbl]), stack, ren)
    | .labelStmt lbl inner =>
      let (inner', nextStack, nextRen) ← raiiStmt sym retTy lbls stack ren idx inner
      pure (.labelStmt lbl inner', nextStack, nextRen)
    | .assumeStmt c => pure (.assumeStmt (renameExpr ren c), stack, ren)
    | .checkStmt c ln => pure (.checkStmt (renameExpr ren c) ln, stack, ren)
    | .assertStmt c ln => pure (.assertStmt (renameExpr ren c) ln, stack, ren)
    | .staticAssertStmt c msg => pure (.staticAssertStmt (renameExpr ren c) msg, stack, ren)
    | other => pure (other, stack, ren)

private def tempRaiiCtorCls? (sym : SymbolTable) (e : CppExpr) : Option (String × String) :=
  match e with
  | .call [fn] _ _ =>
    let stem? : Option String :=
      if fn.endsWith "__val" then some ((fn.dropEnd 5).toString)
      else if fn.endsWith "__sroa" then some ((fn.dropEnd 6).toString)
      else none
    stem?.bind fun stem =>
      let cls? : Option String :=
        match findCtorByMangled sym stem with
        | some (cls, _) => some cls
        | none => if stem.endsWith "__ctor" then some ((stem.dropEnd 6).toString) else none
      cls?.bind fun cls =>
        match sym.classes.get? cls with
        | some ci =>
          if ci.needsDtor then
            let dm := ci.dtorMangledName.getD s!"{cls}__dtor"
            some (cls, dm)
          else none
        | none => none
  | _ => none

private structure TempMatState where
  pre : List CppStmt := []
  temps : List (String × String × String) := []
  nextId : Nat := 0
  deriving Inhabited

private abbrev TempMatM := StateT TempMatState (Except String)

private def freshRaiiTmp (pfx : String) : TempMatM String := do
  let st ← get
  set { st with nextId := st.nextId + 1 }
  pure s!"__cpp_{pfx}_{st.nextId}"

private def emitTempDtors (ts : List (String × String × String)) : List CppStmt :=
  ts.reverse.map fun (v, _, dm) => CppStmt.exprStmt (.methodCall (.var v) dm [])

private partial def materializeExprTemps (sym : SymbolTable) (allowTopElide : Bool)
    (e : CppExpr) : TempMatM CppExpr := do
  let isolate {α : Type} (act : TempMatM α) :
      TempMatM (List CppStmt × List (String × String × String) × α) := do
    let st0 ← get
    set { st0 with pre := [], temps := [] }
    let r ← act
    let st1 ← get
    set { st1 with pre := st0.pre, temps := st0.temps }
    pure (st1.pre, st1.temps, r)
  match e with
  | .call [fn] isG args =>
    let fi? := sym.fnByMangled.get? fn
    let args' ← (List.range args.length).mapM fun i =>
      let isByVal := match fi?.bind (·.params[i]?) with
        | some p => !p.ty.isAnyRef
        | none => false
      materializeExprTemps sym isByVal args[i]!
    if !allowTopElide then
      if let some (cls, dm) := tempRaiiCtorCls? sym e then
        let tmp ← freshRaiiTmp "rtmp"
        let clsTy := QualType.plain (.structTag [cls] false)
        modify fun s => {
          s with
          pre := s.pre ++ [.decl clsTy tmp (.expr (.call [fn] isG args'))]
          temps := s.temps ++ [(tmp, cls, dm)]
        }
        return .var tmp
    pure (.call [fn] isG args')
  | .methodCall obj meth args =>
    let obj' ← materializeExprTemps sym false obj
    let fi? := sym.fnByMangled.get? meth
    let idxOff := match fi? with | some fi => if fi.isStatic then 0 else 1 | none => 1
    let args' ← (List.range args.length).mapM fun i =>
      let isByVal := match fi?.bind (·.params[i + idxOff]?) with
        | some p => !p.ty.isAnyRef
        | none => false
      materializeExprTemps sym isByVal args[i]!
    pure (.methodCall obj' meth args')
  | .arrowMethodCall ptr meth args =>
    let ptr' ← materializeExprTemps sym false ptr
    let fi? := sym.fnByMangled.get? meth
    let idxOff := match fi? with | some fi => if fi.isStatic then 0 else 1 | none => 1
    let args' ← (List.range args.length).mapM fun i =>
      let isByVal := match fi?.bind (·.params[i + idxOff]?) with
        | some p => !p.ty.isAnyRef
        | none => false
      materializeExprTemps sym isByVal args[i]!
    pure (.arrowMethodCall ptr' meth args')
  | .binary .logand l r =>
    let l' ← materializeExprTemps sym false l
    let (rPre, rTemps, r') ← isolate (materializeExprTemps sym false r)
    if rPre.isEmpty && rTemps.isEmpty then
      pure (.binary .logand l' r')
    else
      let sc ← freshRaiiTmp "rsc"
      let rv ← freshRaiiTmp "rrv"
      let boolT := QualType.plain .bool
      modify fun s => {
        s with
        pre := s.pre ++ [
          .decl boolT sc (.expr (.boolLit false)),
          .ifStmt l' (.block (rPre ++ [.decl boolT rv (.expr r')] ++ emitTempDtors rTemps ++
            [.assign (.var sc) none (.var rv)])) none
        ]
      }
      pure (.var sc)
  | .binary .logor l r =>
    let l' ← materializeExprTemps sym false l
    let (rPre, rTemps, r') ← isolate (materializeExprTemps sym false r)
    if rPre.isEmpty && rTemps.isEmpty then
      pure (.binary .logor l' r')
    else
      let sc ← freshRaiiTmp "rsc"
      let rv ← freshRaiiTmp "rrv"
      let boolT := QualType.plain .bool
      modify fun s => {
        s with
        pre := s.pre ++ [
          .decl boolT sc (.expr (.boolLit true)),
          .ifStmt (.unary .lognot l')
            (.block (rPre ++ [.decl boolT rv (.expr r')] ++ emitTempDtors rTemps ++
              [.assign (.var sc) none (.var rv)])) none
        ]
      }
      pure (.var sc)
  | .binary op l r =>
    pure (.binary op (← materializeExprTemps sym false l) (← materializeExprTemps sym false r))
  | .ternary c t f =>
    let c' ← materializeExprTemps sym false c
    let (tPre, tTemps, t') ← isolate (materializeExprTemps sym false t)
    let (fPre, fTemps, f') ← isolate (materializeExprTemps sym false f)
    if tPre.isEmpty && tTemps.isEmpty && fPre.isEmpty && fTemps.isEmpty then
      pure (.ternary c' t' f')
    else
      throw "temporary RAII object inside '?:' branch must be bound in an 'if/else' statement"
  | .unary op s => pure (.unary op (← materializeExprTemps sym false s))
  | .cast ty s => pure (.cast ty (← materializeExprTemps sym false s))
  | .staticCast ty s => pure (.staticCast ty (← materializeExprTemps sym false s))
  | .reinterpretCast ty s => pure (.reinterpretCast ty (← materializeExprTemps sym false s))
  | .sizeofExpr s => pure (.sizeofExpr (← materializeExprTemps sym false s))
  | .field b fld => pure (.field (← materializeExprTemps sym false b) fld)
  | .arrow p fld => pure (.arrow (← materializeExprTemps sym false p) fld)
  | .index a i =>
    pure (.index (← materializeExprTemps sym false a) (← materializeExprTemps sym false i))
  | .stdMove s => pure (.stdMove (← materializeExprTemps sym allowTopElide s))
  | .stdCall fn ts as =>
    pure (.stdCall fn ts (← as.mapM (materializeExprTemps sym false)))
  | .optSome t? v => pure (.optSome t? (← materializeExprTemps sym false v))
  | .expOk o? e? v? => pure (.expOk o? e? (← v?.mapM (materializeExprTemps sym false)))
  | .expErr o? e? v => pure (.expErr o? e? (← materializeExprTemps sym false v))
  | .spanMake t? p n =>
    pure (.spanMake t? (← materializeExprTemps sym false p) (← materializeExprTemps sym false n))
  | .tupleLit es => pure (.tupleLit (← es.mapM (materializeExprTemps sym false)))
  | .call fn isG args =>
    pure (.call fn isG (← args.mapM (materializeExprTemps sym false)))
  | other => pure other

private def runMatExpr (sym : SymbolTable) (stId : Nat) (allowTopElide : Bool) (e : CppExpr) :
    Except String (List CppStmt × List (String × String × String) × CppExpr × Nat) := do
  let (e', st1) ← (materializeExprTemps sym allowTopElide e).run { nextId := stId }
  pure (st1.pre, st1.temps, e', st1.nextId)

private partial def materializeRaiiTempsList (sym : SymbolTable) (retTy : QualType)
    (stmts : List CppStmt) (stId : Nat := 0) : Except String (List CppStmt × Nat) := do
  let mut id := stId
  let mut out : List CppStmt := []
  for s in stmts do
    let (ss, nextId) ← materializeRaiiTempsStmt sym retTy s id
    id := nextId
    out := out ++ ss
  pure (out, id)
where
  materializeRaiiTempsStmt (sym : SymbolTable) (retTy : QualType) (s : CppStmt) (id : Nat) :
      Except String (List CppStmt × Nat) := do
    match s with
    | .block ss =>
      let (ss', id') ← materializeRaiiTempsList sym retTy ss id
      pure ([.block ss'], id')
    | .exprStmt e =>
      let (pre, temps, e', id') ← runMatExpr sym id false e
      if pre.isEmpty && temps.isEmpty then pure ([.exprStmt e'], id')
      else if (tempRaiiCtorCls? sym e).isSome then
        pure (pre ++ emitTempDtors temps, id')
      else
        pure (pre ++ [.exprStmt e'] ++ emitTempDtors temps, id')
    | .decl ty nm (.expr e) =>
      if ty.isAnyRef then
        if let some (cls, _) := tempRaiiCtorCls? sym e then
          if let .call [fn] isG args := e then
            let (pre, temps, e', id') ← runMatExpr sym id true (.call [fn] isG args)
            let clsTy := QualType.plain (.structTag [cls] false)
            let lext := s!"__cpp_lext_{id'}"
            pure (pre ++ [.decl clsTy lext (.expr e'),
              .decl ty nm (.expr (.var lext))] ++ emitTempDtors temps, id' + 1)
          else pure ([s], id)
        else
          let (pre, temps, e', id') ← runMatExpr sym id false e
          if pre.isEmpty && temps.isEmpty then pure ([.decl ty nm (.expr e')], id')
          else pure (pre ++ [.decl ty nm (.expr e')] ++ emitTempDtors temps, id')
      else
        let (pre, temps, e', id') ← runMatExpr sym id true e
        if pre.isEmpty && temps.isEmpty then pure ([.decl ty nm (.expr e')], id')
        else pure (pre ++ [.decl ty nm (.expr e')] ++ emitTempDtors temps, id')
    | .decl ty nm (.ctorArgs args) =>
      let mut preAll : List CppStmt := []
      let mut tempsAll : List (String × String × String) := []
      let mut args' : List CppExpr := []
      let mut curId := id
      for i in [:args.length] do
        let a := args[i]!
        let allowElide := a matches .call _ _ _
        let (p, ts, a', nxt) ← runMatExpr sym curId allowElide a
        preAll := preAll ++ p
        tempsAll := tempsAll ++ ts
        args' := args' ++ [a']
        curId := nxt
      if preAll.isEmpty && tempsAll.isEmpty then
        pure ([.decl ty nm (.ctorArgs args')], curId)
      else
        pure (preAll ++ [.decl ty nm (.ctorArgs args')] ++ emitTempDtors tempsAll, curId)
    | .assign lv op? rhs =>
      let (pre, temps, rhs', id') ← runMatExpr sym id false rhs
      if pre.isEmpty && temps.isEmpty then pure ([.assign lv op? rhs'], id')
      else pure (pre ++ [.assign lv op? rhs'] ++ emitTempDtors temps, id')
    | .callStmt tgts fn isG args =>
      if tgts.isEmpty then
        let callE := CppExpr.call fn isG args
        if (tempRaiiCtorCls? sym callE).isSome then
          let (pre, temps, _, id') ← runMatExpr sym id false callE
          return (pre ++ emitTempDtors temps, id')
      let mut preAll : List CppStmt := []
      let mut tempsAll : List (String × String × String) := []
      let mut args' : List CppExpr := []
      let mut curId := id
      let fi? := sym.fnByMangled.get? (manglePath fn)
      for i in [:args.length] do
        let isByVal := match fi?.bind (·.params[i]?) with
          | some p => !p.ty.isAnyRef
          | none => false
        let (p, ts, a', nxt) ← runMatExpr sym curId isByVal args[i]!
        preAll := preAll ++ p
        tempsAll := tempsAll ++ ts
        args' := args' ++ [a']
        curId := nxt
      if preAll.isEmpty && tempsAll.isEmpty then
        pure ([.callStmt tgts fn isG args'], curId)
      else
        pure (preAll ++ [.callStmt tgts fn isG args'] ++ emitTempDtors tempsAll, curId)
    | .retStmt [v] =>
      let (pre, temps, v', id') ← runMatExpr sym id (!retTy.isAnyRef) v
      if pre.isEmpty && temps.isEmpty then pure ([.retStmt [v']], id')
      else if retTy.isAnyRef then
        throw "cannot return reference to temporary RAII object"
      else if retTy.ty == .void then
        pure (pre ++ [.exprStmt v'] ++ emitTempDtors temps ++ [.retStmt []], id')
      else
        let rv := s!"__cpp_rrv_{id'}"
        pure (pre ++ [.decl retTy rv (.expr v')] ++ emitTempDtors temps ++
          [.retStmt [.var rv]], id' + 1)
    | .ifStmt c t e? =>
      let (pre, temps, c', id1) ← runMatExpr sym id false c
      let (tSs, id2) ← materializeRaiiTempsStmt sym retTy t id1
      let t' := match tSs with | [one] => one | many => .block many
      let (e'?, id3) ← match e? with
        | some els =>
          let (eSs, idx) ← materializeRaiiTempsStmt sym retTy els id2
          pure (some (match eSs with | [one] => one | many => .block many), idx)
        | none => pure (none, id2)
      if pre.isEmpty && temps.isEmpty then pure ([.ifStmt c' t' e'?], id3)
      else
        let cb := s!"__cpp_rif_{id3}"
        pure (pre ++ [.decl (QualType.plain .bool) cb (.expr c')] ++ emitTempDtors temps ++
          [.ifStmt (.var cb) t' e'?], id3 + 1)
    | .whileStmt c b =>
      let (pre, temps, c', id1) ← runMatExpr sym id false c
      let (bSs, id2) ← materializeRaiiTempsStmt sym retTy b id1
      let b' := match bSs with | [one] => one | many => .block many
      if pre.isEmpty && temps.isEmpty then pure ([.whileStmt c' b'], id2)
      else
        let cb := s!"__cpp_rwl_{id2}"
        let bBody := match b' with | .block xs => xs | one => [one]
        let guard := CppStmt.ifStmt (.unary .lognot (.var cb)) (.block [.breakStmt]) none
        let head := pre ++ [.decl (QualType.plain .bool) cb (.expr c')] ++
          emitTempDtors temps ++ [guard]
        pure ([.whileStmt (.boolLit true) (.block (head ++ bBody))], id2 + 1)
    | .doWhileStmt b c =>
      let (bSs, id1) ← materializeRaiiTempsStmt sym retTy b id
      let (pre, temps, c', id2) ← runMatExpr sym id1 false c
      if !pre.isEmpty || !temps.isEmpty then
        throw "temporary RAII object inside 'do-while' condition is unsupported"
      let b' := match bSs with | [one] => one | many => .block many
      pure ([.doWhileStmt b' c'], id2)
    | .forStmt i? c? st? b =>
      let (iSs?, id1) ← match i? with
        | some i => let (xs, n) ← materializeRaiiTempsStmt sym retTy i id; pure (some xs, n)
        | none => pure (none, id)
      let (c'?, id2) ← match c? with
        | some c =>
          let (pre, temps, c', n) ← runMatExpr sym id1 false c
          if !pre.isEmpty || !temps.isEmpty then
            throw "temporary RAII object inside 'for' condition is unsupported"
          pure (some c', n)
        | none => pure (none, id1)
      let (st'?, id3) ← match st? with
        | some st =>
          let (xs, n) ← materializeRaiiTempsStmt sym retTy st id2
          if xs.length != 1 then
            throw "temporary RAII object inside 'for' step expression is unsupported"
          pure (some xs.head!, n)
        | none => pure (none, id2)
      let (bSs, id4) ← materializeRaiiTempsStmt sym retTy b id3
      let b' := match bSs with | [one] => one | many => .block many
      match iSs? with
      | none => pure ([.forStmt none c'? st'? b'], id4)
      | some [iOne] => pure ([.forStmt (some iOne) c'? st'? b'], id4)
      | some iMany =>
        let lead := iMany.dropLast
        let iLast := iMany.getLast!
        pure ([.block (lead ++ [.forStmt (some iLast) c'? st'? b'])], id4)
    | .switchStmt sc arms =>
      let (pre, temps, sc', id1) ← runMatExpr sym id false sc
      let mut arms' : List CppSwitchArm := []
      let mut curId := id1
      for a in arms do
        let (b', nxt) ← materializeRaiiTempsList sym retTy a.body curId
        arms' := arms' ++ [{ a with body := b' }]
        curId := nxt
      if pre.isEmpty && temps.isEmpty then
        pure ([.switchStmt sc' arms'], curId)
      else
        let sv := s!"__cpp_rsw_{curId}"
        pure (pre ++ [.decl (QualType.plain CppType.i64) sv (.expr (.staticCast
          (QualType.plain CppType.i64) sc'))] ++ emitTempDtors temps ++
          [.switchStmt (.var sv) arms'], curId + 1)
    | .labelStmt l inner =>
      let (xs, id') ← materializeRaiiTempsStmt sym retTy inner id
      match xs with
      | [] => pure ([.labelStmt l .empty], id')
      | h :: tl => pure (.labelStmt l h :: tl, id')
    | _ => pure ([s], id)

/-- Ensure every by-value RAII parameter has a concrete identifier so its destructor can run. -/
private def ensureNamedRaiiParams (sym : SymbolTable) (params : List ParamDecl) : List ParamDecl :=
  ((List.range params.length).zip params).map fun (idx, p) =>
    if p.name.isNone && (isRaiiDecl sym p.ty).isSome then
      { p with name := some s!"__cpp_unm_{idx}" }
    else p

/-- Insert RAII destructors throughout a single function/method/ctor/dtor body (including
LIFO destruction of any by-value RAII parameters in `params` not already wrapped as `*__mvin`). -/
private def insertRaiiInBody (sym : SymbolTable) (retTy : QualType) (params : List ParamDecl)
    (body : List CppStmt) : Except String (List CppStmt) := do
  let initObjs : List LiveObj := params.foldl (fun acc p =>
    match p.name with
    | some pnm =>
      match isManagedRaiiDecl sym p.ty pnm with
      | some (cls, dm, arrLen?) =>
        { origName := pnm, varName := pnm, className := cls, dtorMangled := dm,
          arrayLen? := arrLen? } :: acc
      | none => acc
    | none => acc) []
  let (matBody, _) ← materializeRaiiTempsList sym retTy body 0
  let lbls ← scanLabelsList sym [] matBody {} initObjs.length
  let initStack : List ScopeFrame := [{ kind := .fnBody, path := [], objs := initObjs }]
  let ((body', stAfter, _), _) ← (raiiStmtList sym retTy lbls initStack {} matBody).run {}
  let fnObjs := (stAfter.head?.map (·.objs)).getD []
  if !fnObjs.isEmpty && cppBlockMayFallThrough body' then
    pure (body' ++ emitDtorCalls fnObjs)
  else
    pure body'

/-- Build reverse-order member-subobject destruction statements for class `ci` (Path 7). -/
private def buildSubobjDtorStmts (sym : SymbolTable) (ci : ClassInfo) : List CppStmt := Id.run do
  let mut out : List CppStmt := []
  for fi in ci.fields.reverse do
    match fi.ty.ty with
    | .structTag [subCls] _ | .named [subCls] _ =>
      if let some subCi := sym.classes.get? subCls then
        if let some dm := subCi.dtorMangledName then
          out := out ++ [.exprStmt (.methodCall (.arrow .thisExpr fi.name) dm [])]
    | .array elem (some n) =>
      if let some subCls := classNameOfQualType? sym elem then
        if let some subCi := sym.classes.get? subCls then
          if let some dm := subCi.dtorMangledName then
            let idxNm := s!"__cpp_didx_{fi.name}"
            let idxTy := QualType.plain CppType.u64
            let initS := CppStmt.decl idxTy idxNm (.expr (.intLit (Int.ofNat n) .ull true))
            let condE := CppExpr.binary .gt (.var idxNm) (.intLit 0 .ull true)
            let decS := CppStmt.assign (.var idxNm) (some .sub) (.intLit 1 .ull true)
            let elemE := CppExpr.index (.arrow .thisExpr fi.name) (.var idxNm)
            let callS := CppStmt.exprStmt (.methodCall elemE dm [])
            out := out ++ [.block [initS, .whileStmt condE (.block [decS, callS])]]
    | _ => pure ()
  return out

/-- Inject `subDtors` before every `return;` inside a destructor body. -/
private partial def injectBeforeDtorRets (subDtors : List CppStmt) (s : CppStmt) : CppStmt :=
  match s with
  | .retStmt [] => .block (subDtors ++ [.retStmt []])
  | .block ss => .block (ss.map (injectBeforeDtorRets subDtors))
  | .ifStmt c t e? =>
    .ifStmt c (injectBeforeDtorRets subDtors t) (e?.map (injectBeforeDtorRets subDtors))
  | .whileStmt c b => .whileStmt c (injectBeforeDtorRets subDtors b)
  | .doWhileStmt b c => .doWhileStmt (injectBeforeDtorRets subDtors b) c
  | .forStmt i? c? st? b => .forStmt i? c? st? (injectBeforeDtorRets subDtors b)
  | .switchStmt sc arms =>
    .switchStmt sc (arms.map fun a => { a with body := a.body.map (injectBeforeDtorRets subDtors) })
  | .labelStmt l inner => .labelStmt l (injectBeforeDtorRets subDtors inner)
  | other => other

/-- Pass 4 entry point: insert deterministic lexical-scope RAII destructors across all functions,
methods, constructors, and destructors (all 8 control-flow exit paths). -/
def insertRaiiDtors (sym : SymbolTable) (unit : CppUnit) : Except String CppUnit := do
  let decls' ← unit.decls.mapM fun d =>
    match d with
    | .fnDecl fd => do
      match fd.body with
      | none => pure d
      | some body =>
        let ps := ensureNamedRaiiParams sym fd.params
        let body' ← insertRaiiInBody sym fd.retTy ps body
        pure (.fnDecl { fd with params := ps, body := some body' })
    | .classDecl cd => do
      if cd.isForwardDecl then return d
      let some ci := sym.classes.get? cd.name | return d
      let methods' ← cd.methods.mapM fun m => do
        match m.body with
        | none => pure m
        | some body =>
          let ps := ensureNamedRaiiParams sym m.params
          pure { m with params := ps, body := some (← insertRaiiInBody sym m.retTy ps body) }
      let ctors' ← cd.ctors.mapM fun c => do
        if c.isDeleted then return c
        match c.body with
        | none => pure c
        | some body =>
          let ps := ensureNamedRaiiParams sym c.params
          pure {
            c with
            params := ps
            body := some (← insertRaiiInBody sym (QualType.plain .void) ps body)
          }
      let dtor' ←
        if ci.needsDtor then
          let rawBody := (cd.dtor.bind (·.body)).getD []
          let body1 ← insertRaiiInBody sym (QualType.plain .void) [] rawBody
          let subDtors := buildSubobjDtorStmts sym ci
          let body2 :=
            if subDtors.isEmpty then body1
            else
              let bRew := body1.map (injectBeforeDtorRets subDtors)
              if cppBlockMayFallThrough bRew then bRew ++ subDtors else bRew
          let baseDtor := cd.dtor.getD { className := cd.name, isInline := true }
          pure (some { baseDtor with body := some body2 })
        else pure cd.dtor
      pure (.classDecl { cd with methods := methods', ctors := ctors', dtor := dtor' })
    | other => pure other
  pure { decls := decls' }

/-! ## PR-CPP-2 End-to-End Pure Pipeline Driver -/

/-- Compile C++0 source with PR-CPP-1 + PR-CPP-2 passes (Namespaces + Classes + Visibility +
Constructors + SROA + Deterministic Lexical RAII + Two-Tier Ref ABI) into a `C0.TranslationUnit`. -/
def compileCpp0ClassRaii (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) : Except String TranslationUnit := do
  let unit0 ← parseCpp0 src headers
  let (unit1, sym1) ← resolveNamespacesAndCollect unit0
  let (unit1m, sym1h, plan) ← buildClassHierarchies unit1 sym1
  let sym2 ← collectClassesWithPlan plan unit1m sym1h
  let sym2 := populateAliasReinterpretInfo sym2 unit1m
  let hooks := ResolveHooks.compose classHooks extraHooks
  let unit3a ← checkAndResolveBodies hooks sym2 unit1m
  let unit3b ← checkClassBodies hooks sym2 unit3a
  let unit4 ← insertRaiiDtors sym2 unit3b
  let unit5 ← lowerClassesAndSroa sym2 unit4
  lowerRefsAndEmitC0 sym2 unit5

/-- Compile C++0 source with the PR-CPP-2 pipeline and pretty-print the desugared C0 source. -/
def compileCpp0ClassRaiiToC0Str (src : String) (headers : Std.HashMap String String := {})
    (extraHooks : ResolveHooks := {}) : Except String String := do
  let tu ← compileCpp0ClassRaii src headers extraHooks
  pure (emitC0TU tu)

end LeanQbe.T.Frontend.C0.Cpp
