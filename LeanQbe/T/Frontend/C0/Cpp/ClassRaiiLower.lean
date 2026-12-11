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
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# C++0 Class, Register-Handle & SROA Lowering (`ClassRaiiLower`)

Implements Pass 5 (`lowerClassesAndSroa`) and shared class/SROA metadata helpers for PR-CPP-2:
* Deep `ClassKind` classification (`.regHandle ≤ 8B`, `.sroa ≤ 7` flattened scalar fields
  including nested `.sroa` / `.regHandle` subobjects, `.memOnly`).
* Lowers C++0 classes, methods (`const`/mutating/`static`), constructors (member-initializer lists
  in declaration order + field defaults), and destructors (user body + reverse-order member
  subobject destructors) into pure C0-ready `CppUnit` declarations for Pass 6 (`ConstRef`).
* Lazily synthesizes `static inline` helpers (`__ctor__val`, `__ctor__sroa`, `__ctor__mem`,
  `__dtor__val`, `__dtor__sroa`, `__dtor__mem`, `__val`, `__sroa`) with trailing explicit
  `return` so `C0.Lower` uses its zero-group fast inline path.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Shared Class & SROA Classification Helpers -/

/-- Whether a class requires destruction (user, subobject, or virtual destructor). -/
def ClassInfo.needsDtor (ci : ClassInfo) : Bool :=
  ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor

/-- Internal marker prefix encoding dynamic virtual method dispatch `recvCls:methMangled`. -/
def virtDispatchPrefix : String := "__cpp0_virt__:"

/-- Internal marker prefix encoding dynamic virtual destructor dispatch `recvCls`. -/
def virtDtorDispatchPrefix : String := "__cpp0_vdtor__:"

def mkVirtDispatchTag (recvCls methMangled : String) : String :=
  s!"{virtDispatchPrefix}{recvCls}:{methMangled}"

def parseVirtDispatchTag? (tag : String) : Option (String × String) :=
  if tag.startsWith virtDispatchPrefix then
    let rest := (tag.drop virtDispatchPrefix.length).toString
    match rest.splitOn ":" with
    | [rCls, mMang] => some (rCls, mMang)
    | _ => none
  else none

def mkVirtDtorDispatchTag (recvCls : String) : String :=
  s!"{virtDtorDispatchPrefix}{recvCls}"

def parseVirtDtorDispatchTag? (tag : String) : Option String :=
  if tag.startsWith virtDtorDispatchPrefix then
    some (tag.drop virtDtorDispatchPrefix.length).toString
  else none

/-- Extract canonical class name if `qt` (ignoring `const`, not a ref/ptr) is a known class. -/
def classNameOfQualType? (sym : SymbolTable) (qt : QualType) : Option String :=
  match qt.ty with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if sym.classes.contains nm then some nm else none
  | _ => none

/-- Extract canonical class name if `qt` is a `struct`/`class` (excluding `union`). -/
def nonUnionClassOfQualType? (sym : SymbolTable) (qt : QualType) : Option String :=
  match classNameOfQualType? sym qt with
  | some nm =>
    match sym.classes.get? nm with
    | some ci => if ci.isUnion then none else some nm
    | none => none
  | none => none

/-- Check whether `params` has the signature of a copy constructor `C(const C &)` or `C(C &)`. -/
def isCopyCtorSig (clsCanon : String) (params : List ParamDecl) : Bool :=
  match params with
  | [p] =>
    match p.ty.ty with
    | .ref inner =>
      match inner.ty with
      | .structTag [nm] _ | .named [nm] _ => nm == clsCanon
      | _ => false
    | _ => false
  | _ => false

/-- Check whether `f` contains an `f64` type (incompatible with C0 multi-return/reg bitcast). -/
partial def qualTypeHasF64 (sym : SymbolTable) (qt : QualType) (fuel : Nat := 16) : Bool :=
  if fuel == 0 then false
  else match qt.ty with
  | .f64 => true
  | .array e _ => qualTypeHasF64 sym e (fuel - 1)
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => ci.fields.any fun f => qualTypeHasF64 sym f.ty (fuel - 1)
    | none => false
  | .anonAggregate _ flds => flds.any fun f => qualTypeHasF64 sym f.ty (fuel - 1)
  | _ => false

/-- Check whether any field is a nested struct/union whose size is strictly smaller than `parentSz`,
which cannot be bit-extracted as a whole struct value in `C0.Lower`. -/
def hasSmallerStructField (sym : SymbolTable) (parentSz : Nat) (fields : List FieldInfo) : Bool :=
  fields.any fun f =>
    match classNameOfQualType? sym f.ty with
    | some subNm =>
      match sym.classes.get? subNm with
      | some subCi => subCi.sizeBytes < parentSz || subCi.needsDtor
      | none => false
    | none => false

/-- Recursively flatten `fields` into SROA scalar `(fieldKey, qualType)` pairs (cap `≤ 7`, no
bitfields, no `f64`, no unions/arrays). Nested `.sroa` subobjects flatten with `__f_` keys;
nested `.regHandle` subobjects remain single scalar registers. -/
partial def flattenSroaFields (sym : SymbolTable) (fields : List FieldInfo)
    (fuel : Nat := 16) : Option (List (String × QualType)) :=
  if fuel == 0 || fields.isEmpty then none
  else
    let rec go (fs : List FieldInfo) (acc : List (String × QualType)) :
        Option (List (String × QualType)) :=
      match fs with
      | [] => if acc.isEmpty || acc.length > 7 then none else some acc
      | f :: rest =>
        if f.bitWidth.isSome then none
        else match f.ty.ty with
        | .bool | .int _ _ | .ptr _ | .fnPtr _ _ | .enumTag _ _ =>
          go rest (acc ++ [(f.name, { f.ty with isConst := false })])
        | .structTag [subNm] _ | .named [subNm] _ =>
          match sym.classes.get? subNm with
          | some subCi =>
            match subCi.kind with
            | .regHandle _ =>
              go rest (acc ++ [(f.name, QualType.plain (.structTag [subNm] false))])
            | .sroa subFlat =>
              let prefixed := subFlat.map fun (sf, sty) => (s!"{f.name}__f_{sf}", sty)
              go rest (acc ++ prefixed)
            | .memOnly => none
          | none => none
        | _ => none
    go fields []

/-- Deep storage/ABI classification used by `collectClasses` after subobject layouts settle. -/
def classifyClassKindDeep (sym : SymbolTable) (isUnion : Bool) (sizeBytes : Nat)
    (fields : List FieldInfo) (rawFields : List CppFieldDecl)
    (isPolymorphic : Bool := false) : ClassKind :=
  if isPolymorphic then
    .memOnly
  else
    let hasAnonField := rawFields.any fun f => f.name.isNone
    let hasF64 := fields.any fun f => qualTypeHasF64 sym f.ty
    let hasArr := fields.any fun f => f.ty.ty matches .array _ _
    let isRegSz := sizeBytes == 1 || sizeBytes == 2 || sizeBytes == 4 || sizeBytes == 8
    if !isUnion && isRegSz && !hasF64 && !hasArr &&
        !hasSmallerStructField sym sizeBytes fields then
      .regHandle sizeBytes
    else if !isUnion && !hasAnonField then
      match flattenSroaFields sym fields with
      | some flat => .sroa flat
      | none => .memOnly
    else
      .memOnly

/-- If `qt` is a non-reference value `.sroa` class, return `(clsCanon, flattenedScalarFields)`. -/
def sroaFieldsOfValueQual? (sym : SymbolTable) (qt : QualType) :
    Option (String × List (String × QualType)) :=
  if qt.isAnyRef then none
  else match classNameOfQualType? sym qt with
  | some cls =>
    match sym.classes.get? cls with
    | some ci => match ci.kind with
      | .sroa flat => some (cls, flat)
      | _ => none
    | none => none
  | none => none

/-- Look up `(clsCanon, MethodInfo)` across all classes in `sym` by unique `mangledName`. -/
def findMethodByMangled (sym : SymbolTable) (mangled : String) : Option (String × MethodInfo) :=
  sym.classes.toList.findSome? fun (clsNm, ci) =>
    ci.methods.toList.findSome? fun (_, mis) =>
      (mis.find? (·.mangledName == mangled)).map fun mi => (clsNm, mi)

/-- Look up `(clsCanon, CtorInfo)` across all classes in `sym` by unique `mangledName`. -/
def findCtorByMangled (sym : SymbolTable) (mangled : String) : Option (String × CtorInfo) :=
  sym.classes.toList.findSome? fun (clsNm, ci) =>
    (ci.ctors.find? (·.mangledName == mangled)).map fun c => (clsNm, c)

/-- Look up class canonical name owning a destructor mangled name `<cls>__dtor`. -/
def findClassByDtorMangled (sym : SymbolTable) (dtorMangled : String) : Option String :=
  sym.classes.toList.findSome? fun (clsNm, ci) =>
    if ci.dtorMangledName == some dtorMangled then some clsNm else none

/-- Default zero-value expression for a scalar `QualType`. -/
partial def zeroExprForQualType (sym : SymbolTable) (qt : QualType) : CppExpr :=
  match qt.ty with
  | .bool => .boolLit false
  | .ptr _ => .nullptr
  | .fnPtr _ _ => .intLit 0 .u true
  | .f64 => .floatLit 0
  | .int false 64 => .intLit 0 .ull true
  | .int true 64 => .intLit 0 .ll true
  | .int false 32 => .intLit 0 .u true
  | .int _ _ => .intLit 0 .none true
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => zeroExprForQualType sym ei.baseTy
    | none => .intLit 0 .none true
  | _ => .intLit 0 .none true

/-- Check whether `e` is a compile-time constant true expression (mirrors `C0.Layout`). -/
def isConstTrueCpp : CppExpr → Bool
  | .boolLit true => true
  | .intLit v _ _ => v != 0
  | _ => false

/-- Check whether a statement contains an unnested `break` (mirrors `C0.Layout.stmtHasBreak`). -/
partial def cppStmtHasBreak : CppStmt → Bool
  | .breakStmt => true
  | .block ss => ss.any cppStmtHasBreak
  | .ifStmt _ t e? => cppStmtHasBreak t || (e?.map cppStmtHasBreak |>.getD false)
  | .labelStmt _ s => cppStmtHasBreak s
  | _ => false

mutual
  /-- Whether a statement block may fall through to the end (mirrors `C0.Layout`). -/
  partial def cppBlockMayFallThrough (ss : List CppStmt) : Bool :=
    ss.foldl (fun reach st =>
      match st with
      | .labelStmt _ inner => cppStmtMayFallThrough inner
      | _ => reach && cppStmtMayFallThrough st) true

  /-- Whether a statement may fall through normally (mirrors `C0.Layout.stmtMayFallThrough`). -/
  partial def cppStmtMayFallThrough : CppStmt → Bool
    | .retStmt _ | .breakStmt | .continueStmt | .gotoStmt _ => false
    | .ifStmt _ t (some e) => cppStmtMayFallThrough t || cppStmtMayFallThrough e
    | .ifStmt _ _ none => true
    | .whileStmt cond b => !(isConstTrueCpp cond && !cppStmtHasBreak b)
    | .doWhileStmt b cond => !(isConstTrueCpp cond && !cppStmtHasBreak b)
    | .forStmt _ none _ b => cppStmtHasBreak b
    | .forStmt _ (some cond) _ b => !(isConstTrueCpp cond && !cppStmtHasBreak b)
    | .switchStmt _ arms =>
      if !(arms.any (·.hasDefault)) || arms.any (fun a => a.body.any cppStmtHasBreak) then true
      else match arms.getLast? with
        | some last => cppBlockMayFallThrough last.body
        | none => true
    | .block ss => cppBlockMayFallThrough ss
    | .labelStmt _ s => cppStmtMayFallThrough s
    | _ => true
end

/-! ## Pass 5: Class, Register-Handle & SROA Lowering (`lowerClassesAndSroa`) -/

private inductive HelperKind : Type
  | ctorVal (clsCanon : String) (ctorMangled : String)
  | ctorSroa (clsCanon : String) (ctorMangled : String)
  | ctorMem (clsCanon : String) (ctorMangled : String)
  | dtorVal (clsCanon : String)
  | dtorSroa (clsCanon : String)
  | dtorMem (clsCanon : String)
  | methodVal (clsCanon : String) (methMangled : String)
  | methodCVal (clsCanon : String) (methMangled : String)
  | methodSroa (clsCanon : String) (methMangled : String)
  deriving Repr, BEq, Inhabited

private def HelperKind.fnName : HelperKind → String
  | .ctorVal _ m => s!"{m}__val"
  | .ctorSroa _ m => s!"{m}__sroa"
  | .ctorMem _ m => s!"{m}__mem"
  | .dtorVal c => s!"{c}__dtor__val"
  | .dtorSroa c => s!"{c}__dtor__sroa"
  | .dtorMem c => s!"{c}__dtor__mem"
  | .methodVal _ m => s!"{m}__val"
  | .methodCVal _ m => s!"{m}__cval"
  | .methodSroa _ m => s!"{m}__sroa"

private inductive ThisRep : Type
  | none
  | memThis (clsCanon : String)
  | regThis (clsCanon : String)
  | sroaThis (clsCanon : String) (fields : List (String × QualType))
  deriving Repr, BEq, Inhabited

private inductive LocalRep : Type
  | scalar (ty : QualType) (isMemRef : Bool)
  | sroaLocal (clsCanon : String) (fields : List (String × QualType))
  | memLocal (clsCanon : String) (ty : QualType)
  deriving Repr, BEq, Inhabited

private structure SroaCtx : Type where
  sym : SymbolTable
  thisRep : ThisRep := .none
  locals : List (String × LocalRep) := []
  /-- Expected pre-Pass-5 return type of the enclosing function/method (when not `retRewrite`). -/
  retTy : Option QualType := none
  /-- Return rewriting mode for synthesized `__val` / `__sroa` ctors and mutating methods. -/
  retRewrite : Option (List CppExpr) := none
  /-- Forbid hoisting mutating calls (inside short-circuit RHS or loop conditions). -/
  forbidHoist : Bool := false
  /-- Local class/struct variables forced onto `.memLocal` (`Expr.stackalloc`) due to `&local`. -/
  forceMemLocals : Std.HashSet String := {}
  deriving Inhabited

private def SroaCtx.lookupLocal (ctx : SroaCtx) (nm : String) : Option LocalRep :=
  (ctx.locals.find? (·.1 == nm)).map (·.2)

private def SroaCtx.pushLocal (ctx : SroaCtx) (nm : String) (rep : LocalRep) : SroaCtx :=
  { ctx with locals := (nm, rep) :: ctx.locals }

private structure SroaLowerState : Type where
  freshId : Nat := 0
  seenHelpers : Std.HashSet String := {}
  pendingHelpers : List HelperKind := []
  deriving Inhabited

private abbrev SroaM := StateT SroaLowerState (Except String)

private def freshTmp (pfx : String) : SroaM String := do
  let st ← get
  set { st with freshId := st.freshId + 1 }
  pure s!"__cpp_{pfx}_{st.freshId}"

private def requestHelper (hk : HelperKind) : SroaM Unit := do
  let nm := hk.fnName
  modify fun st =>
    if st.seenHelpers.contains nm then st
    else {
      st with
      seenHelpers := st.seenHelpers.insert nm
      pendingHelpers := st.pendingHelpers ++ [hk]
    }

/-- Collect field access chain `root.f1.f2...` from a `CppExpr`. -/
private def collectCppFieldChain : CppExpr → List String → CppExpr × List String
  | .field base fld, acc => collectCppFieldChain base (fld :: acc)
  | root, acc => (root, acc)

/-- Collect field access chain from a `CppLVal`. -/
private def collectCppLValChain : CppLVal → List String → CppLVal × List String
  | .dot base fld, acc => collectCppLValChain base (fld :: acc)
  | root, acc => (root, acc)

/-- Resolve a field chain against flattened SROA scalar fields `fields` prefixed by `varPfx`. -/
private def resolveSroaFieldChain (varPfx : String) (fields : List (String × QualType))
    (chain : List String) : Option (CppExpr × CppLVal) :=
  let rec go (pre : List String) (rem : List String) : Option (CppExpr × CppLVal) :=
    let key := String.intercalate "__f_" pre
    if fields.any (·.1 == key) then
      let baseE : CppExpr := .var s!"{varPfx}__f_{key}"
      let baseLv : CppLVal := .var s!"{varPfx}__f_{key}"
      let finalE := rem.foldl (fun acc f => .field acc f) baseE
      let finalLv := rem.foldl (fun acc f => .dot acc f) baseLv
      some (finalE, finalLv)
    else
      match rem with
      | [] => none
      | r :: rs => go (pre ++ [r]) rs
  match chain with
  | [] => none
  | c :: cs => go [c] cs

/-- Check whether `e` is a memory-backed lvalue in Pass 5 (safe for `&e` pointer passing). -/
private partial def isMemBackedExpr (ctx : SroaCtx) : CppExpr → Bool
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.scalar ty isMemRef) => isMemRef || (ty.ty matches .array _ _)
    | some (.memLocal _ _) => true
    | _ => false
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field base _ => isMemBackedExpr ctx base
  | .call [fn] _ _ =>
    match ctx.sym.fnByMangled.get? fn with
    | some fi => fi.retTy.isRef
    | none => false
  | _ => false

/-- Check whether an lvalue is rooted at a local `.regHandle` register variable (including
`c0_this` inside a `.regThis` method), where C0 forbids compound `op=` / `++` on `.dot`. -/
private def isRegLocalDotLVal (ctx : SroaCtx) (lv : CppLVal) : Bool :=
  match lv with
  | .dot _ _ =>
    let (root, _) := collectCppLValChain lv []
    match root with
    | .var nm =>
      if nm == "c0_this" then
        match ctx.thisRep with | .regThis _ => true | _ => false
      else
        match ctx.lookupLocal nm with
        | some (.scalar ty false) =>
          match classNameOfQualType? ctx.sym ty with
          | some cls =>
            match ctx.sym.classes.get? cls with
            | some ci => (ci.kind matches .regHandle _)
            | none => false
          | none => false
        | _ => false
    | _ => false
  | _ => false

/-- Convert a lowered `CppLVal` (`.dot` chain on a local register var) to `CppExpr`. -/
private partial def regDotLValToExpr : CppLVal → CppExpr
  | .var nm => .var nm
  | .dot b f => .field (regDotLValToExpr b) f
  | .arrow p f => .arrow p f
  | .deref p => .unary .deref p
  | .index a i => .index a i
  | .exprDot b f => .field b f

/-- Build a field-access expression `base.f1.f2` from an SROA flattened key `"f1__f_f2"`. -/
private def fieldAccessFromSroaKey (base : CppExpr) (key : String) : CppExpr :=
  let parts := key.splitOn "__f_"
  parts.foldl (fun acc f => .field acc f) base

/-- Build an assignable field lvalue `base.f1.f2` from an SROA flattened key `"f1__f_f2"`. -/
private def lvalFromSroaKey (base : CppLVal) (key : String) : CppLVal :=
  (key.splitOn "__f_").foldl (fun acc f => .dot acc f) base

/-- Check whether `obj` refers to an SROA local or an SROA subobject of `sroaThis` / SROA local,
returning `(varPfx, clsCanon, subFlatFields)` if so. -/
private def findSroaReceiver (ctx : SroaCtx) (obj : CppExpr) :
    Option (String × String × List (String × QualType)) :=
  match obj with
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.sroaLocal cls flat) => some (nm, cls, flat)
    | _ => none
  | .arrow .thisExpr fld =>
    match ctx.thisRep with
    | .sroaThis clsCanon _ =>
      match ctx.sym.classes.get? clsCanon with
      | some ci =>
        match ci.fields.find? (·.name == fld) with
        | some fi =>
          match classNameOfQualType? ctx.sym fi.ty with
          | some subCls =>
            match ctx.sym.classes.get? subCls with
            | some subCi =>
              match subCi.kind with
              | .sroa subFlat => some (s!"c0_this__f_{fld}", subCls, subFlat)
              | _ => none
            | none => none
          | none => none
        | none => none
      | none => none
    | _ => none
  | .field _ _ =>
    let (root, chain) := collectCppFieldChain obj []
    let walkFieldType (startCls : String) : Option (String × List (String × QualType)) :=
      let rec go (curCls : String) (rem : List String) : Option String :=
        match rem with
        | [] => some curCls
        | f :: rs =>
          match ctx.sym.classes.get? curCls with
          | some ci =>
            match ci.fields.find? (·.name == f) with
            | some fi =>
              match classNameOfQualType? ctx.sym fi.ty with
              | some nextCls => go nextCls rs
              | none => none
            | none => none
          | none => none
      match go startCls chain with
      | some leafCls =>
        match ctx.sym.classes.get? leafCls with
        | some leafCi =>
          match leafCi.kind with
          | .sroa leafFlat => some (leafCls, leafFlat)
          | _ => none
        | none => none
      | none => none
    match root with
    | .var nm =>
      match ctx.lookupLocal nm with
      | some (.sroaLocal startCls _) =>
        (walkFieldType startCls).map fun (leafCls, leafFlat) =>
          (s!"{nm}__f_{String.intercalate "__f_" chain}", leafCls, leafFlat)
      | _ => none
    | .arrow .thisExpr fld0 =>
      match ctx.thisRep with
      | .sroaThis startCls _ =>
        match ctx.sym.classes.get? startCls with
        | some ci =>
          match ci.fields.find? (·.name == fld0) with
          | some fi =>
            match classNameOfQualType? ctx.sym fi.ty with
            | some sub0 =>
              (walkFieldType sub0).map fun (leafCls, leafFlat) =>
                (s!"c0_this__f_{fld0}__f_{String.intercalate "__f_" chain}", leafCls, leafFlat)
            | none => none
          | none => none
        | none => none
      | _ => none
    | _ => none
  | _ => none

/-- Request any helper referenced by a pre-resolved `.call [fn] true args` (e.g. `Cls::init`,
`Cls::destroy`, or temporary `Cls(args)`). -/
private def registerDirectCallHelper (sym : SymbolTable) (fn : String) : SroaM Unit := do
  if fn.endsWith "__mem" then
    let stem := (fn.dropEnd 5).toString
    if let some cls := findClassByDtorMangled sym stem then
      requestHelper (.dtorMem cls)
    else if let some (cls, _) := findCtorByMangled sym stem then
      requestHelper (.ctorMem cls stem)
    else if stem.endsWith "__ctor" then
      let cls := (stem.dropEnd 6).toString
      if sym.classes.contains cls then requestHelper (.ctorMem cls stem)
  else if fn.endsWith "__val" then
    let stem := (fn.dropEnd 5).toString
    if let some (cls, _) := findCtorByMangled sym stem then
      requestHelper (.ctorVal cls stem)
    else if stem.endsWith "__ctor" then
      let cls := (stem.dropEnd 6).toString
      if sym.classes.contains cls then requestHelper (.ctorVal cls stem)
  else if fn.endsWith "__sroa" then
    let stem := (fn.dropEnd 6).toString
    if let some (cls, _) := findCtorByMangled sym stem then
      requestHelper (.ctorSroa cls stem)
    else if stem.endsWith "__ctor" then
      let cls := (stem.dropEnd 6).toString
      if sym.classes.contains cls then requestHelper (.ctorSroa cls stem)

/-- Access `(ptr->__base...).__vtag` across `depth` inheritance hops (`0` = `ptr->__vtag`). -/
def projectPtrVtagExpr (ptr : CppExpr) (depth : Nat) : CppExpr :=
  if depth == 0 then
    .arrow ptr "__vtag"
  else
    let b0 := CppExpr.arrow ptr "__base"
    let bk := (List.range (depth - 1)).foldl (fun acc _ => .field acc "__base") b0
    .field bk "__vtag"

/-- Assignable lvalue `(ptr->__base...).__vtag` across `depth` hops. -/
private def resolveDirectCallSroaRet? (sym : SymbolTable) (fn : String) :
    SroaM (Option (List (String × QualType))) := do
  if fn.endsWith "__sroa" then
    let stem := (fn.dropEnd 6).toString
    let cls? :=
      if let some (cls, _) := findCtorByMangled sym stem then some cls
      else if stem.endsWith "__ctor" then some ((stem.dropEnd 6).toString)
      else none
    match cls? with
    | some cls =>
      requestHelper (.ctorSroa cls stem)
      pure ((sym.classes.get? cls).bind fun ci =>
        match ci.kind with | .sroa fl => some fl | _ => none)
    | none => pure none
  else
    pure ((sym.fnByMangled.get? fn).bind fun fi =>
      (sroaFieldsOfValueQual? sym fi.retTy).map (·.2))

private def allocSroaTargets (pfx : String) (flat : List (String × QualType)) :
    SroaM (List CppCallTarget × List CppExpr) := do
  let mut tgts : List CppCallTarget := []
  let mut vars : List CppExpr := []
  for (_, t) in flat do
    let tmp ← freshTmp pfx
    tgts := tgts ++ [.decl t tmp]
    vars := vars ++ [.var tmp]
  pure (tgts, vars)

private def methodCallSroaRet? (sym : SymbolTable) (meth : String) :
    Option (List (String × QualType)) :=
  (findMethodByMangled sym meth).bind fun (_, mi) =>
    (sroaFieldsOfValueQual? sym mi.retTy).map (·.2)

/-- Look up pre-Pass-5 parameter types for a direct or helper callee `fn`, used to distinguish
by-value `.sroa` parameters from `T&` / `const T&` reference parameters. -/
private def expectedParamTysForCallee (sym : SymbolTable) (fn : String) :
    Option (List QualType) :=
  if let some fi := sym.fnByMangled.get? fn then
    some (fi.params.map (·.ty))
  else
    let stem? :=
      if fn.endsWith "__sroa" then some (fn.dropEnd 6).toString
      else if fn.endsWith "__val" then some (fn.dropEnd 5).toString
      else if fn.endsWith "__cval" then some (fn.dropEnd 6).toString
      else none
    match stem? with
    | some stem =>
      if let some (_, ci) := findCtorByMangled sym stem then
        some (ci.params.map (·.ty))
      else if let some (cls, mi) := findMethodByMangled sym stem then
        let thisQt := QualType.plain (.structTag [cls] false)
        some (if mi.isStatic then mi.params.map (·.ty) else thisQt :: mi.params.map (·.ty))
      else none
    | none =>
      if fn.endsWith "__mem" then
        let stem := (fn.dropEnd 5).toString
        if let some (cls, ci) := findCtorByMangled sym stem then
          let ptrQt := QualType.plain (.ptr (QualType.plain (.structTag [cls] false)))
          some (ptrQt :: ci.params.map (·.ty))
        else none
      else none

/-- Expand a local `.sroaLocal`, promoted `.memLocal` (of `.sroa` class), memory-backed `.sroa`
reference, or SROA subobject receiver into its flattened scalar expressions when passed by value. -/
private def sroaArgExprsForValue (ctx : SroaCtx) (e : CppExpr) : Option (List CppExpr) :=
  match e with
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.sroaLocal _ flat) =>
      some (flat.map fun (sf, _) => CppExpr.var s!"{nm}__f_{sf}")
    | some (.memLocal cls _) =>
      match ctx.sym.classes.get? cls with
      | some ci =>
        match ci.kind with
        | .sroa flat => some (flat.map fun (sf, _) => fieldAccessFromSroaKey (.var nm) sf)
        | _ => none
      | none => none
    | some (.scalar qt true) =>
      match sroaFieldsOfValueQual? ctx.sym qt.stripRef with
      | some (_, flat) => some (flat.map fun (sf, _) => fieldAccessFromSroaKey (.var nm) sf)
      | none => none
    | _ => none
  | _ =>
    (findSroaReceiver ctx e).map fun (pfx, _, flat) =>
      flat.map fun (sf, _) => CppExpr.var s!"{pfx}__f_{sf}"

private partial def isSroaAddrRoot : CppExpr → Bool
  | .unary .deref _ | .arrow _ _ | .index _ _ => true
  | .field b _ => isSroaAddrRoot b
  | _ => false

private partial def isSroaVarRoot : CppExpr → Bool
  | .var _ => true
  | .field b _ => isSroaVarRoot b
  | _ => false

private def hoistSroaSourceOnce (ctx : SroaCtx) (clsCanon : String) (e : CppExpr) :
    SroaM (List CppStmt × CppExpr) := do
  if isSroaVarRoot e then
    pure ([], e)
  else if isSroaAddrRoot e then
    let pTmp ← freshTmp "srp"
    let ptrTy := QualType.plain (.ptr (QualType.plain (.structTag [clsCanon] false)))
    pure ([.decl ptrTy pTmp (.expr (.unary .addrOf e))], .unary .deref (.var pTmp))
  else
    let isSmallReg := match ctx.sym.classes.get? clsCanon with
      | some ci => ci.sizeBytes == 1 || ci.sizeBytes == 2 || ci.sizeBytes == 4 || ci.sizeBytes == 8
      | none => false
    if isSmallReg then
      let vTmp ← freshTmp "srv"
      let clsTy := QualType.plain (.structTag [clsCanon] false)
      pure ([.decl clsTy vTmp (.expr e)], .var vTmp)
    else
      pure ([], e)

private def projectPtrVtagLVal (ptr : CppExpr) (depth : Nat) : CppLVal :=
  if depth == 0 then
    .arrow ptr "__vtag"
  else
    let b0 := CppLVal.arrow ptr "__base"
    let bk := (List.range (depth - 1)).foldl (fun acc _ => .dot acc "__base") b0
    .dot bk "__vtag"

/-- Project a pointer `ptr` of static class `subCls` to `&(ptr->__base...)` of `baseCls`. -/
private def projectPtrToBase (sym : SymbolTable) (ptr : CppExpr) (subCls baseCls : String) :
    CppExpr :=
  match baseChainDepth sym subCls baseCls with
  | some (d + 1) =>
    let b0 := CppExpr.arrow ptr "__base"
    let bk := (List.range d).foldl (fun acc _ => .field acc "__base") b0
    .unary .addrOf bk
  | _ => ptr

private def isDuplicablePtrExpr : CppExpr → Bool
  | .var _ | .unary .addrOf (.var _) => true
  | _ => false

private def finishVirtDtorCall (ctx : SroaCtx) (recvCls : String)
    (hR hArgs : List CppStmt) (rawPtr : CppExpr) : SroaM (List CppStmt × CppExpr) := do
  let some recvCi := ctx.sym.classes.get? recvCls
    | throw s!"unknown class '{recvCls}' in virtual destructor dispatch"
  let some vdtorTbl := recvCi.vdtorTableName
    | throw s!"missing virtual destructor table on '{recvCls}'"
  let some polyRoot := recvCi.polyRoot
    | throw s!"missing polymorphic root on '{recvCls}'"
  let (hBind, pUse) ←
    if isDuplicablePtrExpr rawPtr then pure (hR, rawPtr)
    else
      let tmp ← freshTmp "vdrecv"
      let pTy := QualType.plain (.ptr (QualType.plain (.structTag [recvCls] false)))
      pure (hR ++ [.decl pTy tmp (.expr rawPtr)], .var tmp)
  let depth := (baseChainDepth ctx.sym recvCls polyRoot).getD 0
  let vtagE := projectPtrVtagExpr pUse depth
  let rootPtrTy := QualType.plain (.ptr (QualType.plain (.structTag [polyRoot] false)))
  let thisArg := if recvCls == polyRoot then pUse else .cast rootPtrTy pUse
  pure (hBind ++ hArgs, .call [mkCallTableCallee vdtorTbl] true [vtagE, thisArg])

private def finishVirtMethodCall (ctx : SroaCtx) (recvCls realMangled : String)
    (hR hArgs : List CppStmt) (rawPtr : CppExpr) (args' : List CppExpr) :
    SroaM (List CppStmt × CppExpr) := do
  let some (_, mi) := findMethodByMangled ctx.sym realMangled
    | throw s!"unknown virtual method '{realMangled}' in ClassRaiiLower"
  let some vtblName := mi.vtableName
    | throw s!"missing vtable name on virtual method '{realMangled}'"
  let some introCls := mi.vtableRoot
    | throw s!"missing vtable root on virtual method '{realMangled}'"
  let some introCi := ctx.sym.classes.get? introCls
    | throw s!"unknown vtable intro class '{introCls}'"
  let some polyRoot := introCi.polyRoot
    | throw s!"missing polymorphic root on '{introCls}'"
  let (hBind, pUse) ←
    if isDuplicablePtrExpr rawPtr then pure (hR, rawPtr)
    else
      let tmp ← freshTmp "vrecv"
      let pTy :=
        QualType.plain (.ptr { ty := .structTag [recvCls] false, isConst := mi.isConst })
      pure (hR ++ [.decl pTy tmp (.expr rawPtr)], .var tmp)
  let depth := (baseChainDepth ctx.sym recvCls polyRoot).getD 0
  let vtagRaw := projectPtrVtagExpr pUse depth
  let idxExpr :=
    if introCi.vtagLo == 0 then vtagRaw
    else .binary .sub vtagRaw (.intLit (Int.ofNat introCi.vtagLo) .u true)
  let introPtrTy :=
    QualType.plain (.ptr { ty := .structTag [introCls] false, isConst := mi.isConst })
  let thisArg := if recvCls == introCls then pUse else .cast introPtrTy pUse
  let tblCallee := mkCallTableCallee vtblName
  let rawCall := CppExpr.call [tblCallee] true (idxExpr :: thisArg :: args')
  let slotRet? := (ctx.sym.fnByMangled.get? tblCallee).map (·.retTy)
  let finalCall :=
    match slotRet? with
    | some sRet =>
      if sRet != mi.retTy && !mi.retTy.isRef then .cast mi.retTy rawCall else rawCall
    | none => rawCall
  pure (hBind ++ hArgs, finalCall)

private def emitMutRegCall (ctx : SroaCtx) (varNm clsCanon : String) (mi : MethodInfo)
    (hArgs : List CppStmt) (args' : List CppExpr) (discardRet : Bool) :
    SroaM (List CppStmt × CppExpr) := do
  if ctx.forbidHoist then
    throw (s!"mutating method '{clsCanon}::{mi.methodName}' on local value object cannot " ++
      "appear inside short-circuit or loop condition (bind to a local first)")
  requestHelper (.methodVal clsCanon mi.mangledName)
  let fn := s!"{mi.mangledName}__val"
  let callArgs := CppExpr.var varNm :: args'
  let nRetElems := match sroaFieldsOfValueQual? ctx.sym mi.retTy with
    | some (_, rFlat) => rFlat.length
    | none => if mi.retTy.ty == .void then 0 else 1
  if mi.retTy.ty == .void then
    let upd := CppStmt.assign (.var varNm) none (.call [fn] true callArgs)
    pure (hArgs ++ [upd], .intLit 0 .none true)
  else if discardRet then
    let upd := CppStmt.callStmt (.lval (.var varNm) :: List.replicate nRetElems .discard)
      [fn] true callArgs
    pure (hArgs ++ [upd], .intLit 0 .none true)
  else
    let tmp ← freshTmp "mret"
    let upd := CppStmt.callStmt [.lval (.var varNm), .decl mi.retTy tmp] [fn] true callArgs
    pure (hArgs ++ [upd], .var tmp)

private def emitSroaMethodCall (ctx : SroaCtx) (varPfx clsCanon : String)
    (flat : List (String × QualType)) (mi : MethodInfo)
    (hArgs : List CppStmt) (args' : List CppExpr) (discardRet : Bool) :
    SroaM (List CppStmt × CppExpr) := do
  requestHelper (.methodSroa clsCanon mi.mangledName)
  let fn := s!"{mi.mangledName}__sroa"
  let sroaVars := flat.map fun (sf, _) => s!"{varPfx}__f_{sf}"
  let callArgs := (sroaVars.map CppExpr.var) ++ args'
  if mi.isConst then
    if discardRet then
      match sroaFieldsOfValueQual? ctx.sym mi.retTy with
      | some (_, rFlat) =>
        if rFlat.length > 1 then
          let upd := CppStmt.callStmt (List.replicate rFlat.length .discard) [fn] true callArgs
          return (hArgs ++ [upd], .intLit 0 .none true)
      | none => pure ()
    pure (hArgs, .call [fn] true callArgs)
  else
    if ctx.forbidHoist then
      throw (s!"mutating method '{clsCanon}::{mi.methodName}' on SROA local cannot " ++
        "appear inside short-circuit or loop condition (bind to a local first)")
    let nRetElems := match sroaFieldsOfValueQual? ctx.sym mi.retTy with
      | some (_, rFlat) => rFlat.length
      | none => if mi.retTy.ty == .void then 0 else 1
    let hasRet := nRetElems > 0
    let nRets := sroaVars.length + nRetElems
    if nRets > 7 then
      throw (s!"mutating SROA method '{clsCanon}::{mi.methodName}' needs {nRets} return " ++
        "registers (exceeds C0 limit of 7; pass by 'T &' / 'T *')")
    if nRets > 1 && callArgs.length > 6 then
      throw (s!"mutating SROA method '{clsCanon}::{mi.methodName}' needs {callArgs.length} " ++
        "arguments (exceeds C0 multi-return limit of 6; pass by 'T &' / 'T *')")
    if !hasRet then
      let upd := match sroaVars with
        | [v0] => CppStmt.assign (.var v0) none (.call [fn] true callArgs)
        | _ => CppStmt.callStmt (sroaVars.map fun v => .lval (.var v)) [fn] true callArgs
      pure (hArgs ++ [upd], .intLit 0 .none true)
    else if discardRet then
      let tgts := (sroaVars.map fun v => CppCallTarget.lval (.var v)) ++
        List.replicate nRetElems .discard
      let upd := CppStmt.callStmt tgts [fn] true callArgs
      pure (hArgs ++ [upd], .intLit 0 .none true)
    else
      let tmp ← freshTmp "mret"
      let tgts := (sroaVars.map fun v => CppCallTarget.lval (.var v)) ++ [.decl mi.retTy tmp]
      let upd := CppStmt.callStmt tgts [fn] true callArgs
      pure (hArgs ++ [upd], .var tmp)

private def emitThisMethodCall (ctx : SroaCtx) (clsCanon : String) (ci : ClassInfo)
    (mi : MethodInfo) (hArgs : List CppStmt) (args' : List CppExpr) (discardRet : Bool) :
    SroaM (List CppStmt × CppExpr) := do
  let useMemConst :=
    (ci.kind matches .regHandle _) && mi.isConst && methodUsesMemThis ctx.sym ci mi
  match ctx.thisRep with
  | .memThis thisCls =>
    let thisPtr := projectPtrToBase ctx.sym (.var "c0_this") thisCls clsCanon
    if (ci.kind matches .regHandle _) && mi.isConst && !useMemConst then
      pure (hArgs, .call [mi.mangledName] true (.unary .deref thisPtr :: args'))
    else
      pure (hArgs, .call [mi.mangledName] true (thisPtr :: args'))
  | .regThis _ =>
    if mi.isConst then
      if !useMemConst then
        pure (hArgs, .call [mi.mangledName] true (.var "c0_this" :: args'))
      else
        requestHelper (.methodCVal clsCanon mi.mangledName)
        pure (hArgs, .call [s!"{mi.mangledName}__cval"] true (.var "c0_this" :: args'))
    else
      emitMutRegCall ctx "c0_this" clsCanon mi hArgs args' discardRet
  | .sroaThis _ flat =>
    emitSroaMethodCall ctx "c0_this" clsCanon flat mi hArgs args' discardRet
  | .none => throw "unexpected 'this->' method call outside class"

/-- Rewrite a single `CppExpr`, returning `(hoistedStmts, loweredExpr)`. -/
private partial def lowerSroaExpr (ctx : SroaCtx) (e : CppExpr) :
    SroaM (List CppStmt × CppExpr) := do
  match e with
  | .intLit _ _ _ | .floatLit _ | .boolLit _ | .nullptr | .sizeofTy _ | .offsetof _ _ =>
    pure ([], e)
  | .thisExpr =>
    match ctx.thisRep with
    | .memThis _ => pure ([], .var "c0_this")
    | .regThis _ =>
      throw "'this' pointer cannot escape a register-value method (use a memory-backed class)"
    | .sroaThis _ _ =>
      throw "'this' pointer cannot escape an SROA method (pass by pointer/reference)"
    | .none => throw "unexpected 'this' outside class method"
  | .var nm =>
    match ctx.lookupLocal nm with
    | some (.sroaLocal cls _) =>
      throw s!"SROA local '{nm}' of class '{cls}' cannot be used as a single scalar value"
    | _ => pure ([], .var nm)
  | .cast ty sub =>
    let (h, s') ← lowerSroaExpr ctx sub
    pure (h, .cast ty s')
  | .staticCast ty sub =>
    let (h, s') ← lowerSroaExpr ctx sub
    pure (h, .cast ty s')
  | .reinterpretCast ty sub =>
    let (h, s') ← lowerSroaExpr ctx sub
    pure (h, .cast ty s')
  | .sizeofExpr sub =>
    let (h, s') ← lowerSroaExpr ctx sub
    pure (h, .sizeofExpr s')
  | .unary op sub =>
    let (h, s') ← lowerSroaExpr ctx sub
    pure (h, .unary op s')
  | .binary op l r =>
    let (hl, l') ← lowerSroaExpr ctx l
    let rCtx := if op == .logand || op == .logor then { ctx with forbidHoist := true } else ctx
    let (hr, r') ← lowerSroaExpr rCtx r
    pure (hl ++ hr, .binary op l' r')
  | .ternary c t f =>
    let (hc, c') ← lowerSroaExpr ctx c
    let brCtx := { ctx with forbidHoist := true }
    let (ht, t') ← lowerSroaExpr brCtx t
    let (hf, f') ← lowerSroaExpr brCtx f
    pure (hc ++ ht ++ hf, .ternary c' t' f')
  | .arrow .thisExpr fld =>
    match ctx.thisRep with
    | .memThis _ => pure ([], .arrow (.var "c0_this") fld)
    | .regThis _ => pure ([], .field (.var "c0_this") fld)
    | .sroaThis _ flat =>
      match resolveSroaFieldChain "c0_this" flat [fld] with
      | some (fe, _) => pure ([], fe)
      | none => throw s!"cannot resolve SROA field 'this->{fld}'"
    | .none => throw "unexpected 'this->' outside class method"
  | .arrow p fld =>
    let (h, p') ← lowerSroaExpr ctx p
    pure (h, .arrow p' fld)
  | .field base fld =>
    let (root, chain) := collectCppFieldChain base [fld]
    match root with
    | .var nm =>
      match ctx.lookupLocal nm with
      | some (.sroaLocal _ flat) =>
        match resolveSroaFieldChain nm flat chain with
        | some (fe, _) => return ([], fe)
        | none => throw s!"cannot resolve SROA field '{nm}.{String.intercalate "." chain}'"
      | _ =>
        let (h, b') ← lowerSroaExpr ctx base
        pure (h, .field b' fld)
    | .arrow .thisExpr fld0 =>
      match ctx.thisRep with
      | .sroaThis _ flat =>
        match resolveSroaFieldChain "c0_this" flat (fld0 :: chain) with
        | some (fe, _) => return ([], fe)
        | none => throw s!"cannot resolve SROA subobject field 'this->{fld0}'"
      | .regThis _ =>
        let baseE := chain.foldl (fun acc f => .field acc f) (.field (.var "c0_this") fld0)
        return ([], baseE)
      | .memThis _ =>
        let baseE := chain.foldl (fun acc f => .field acc f) (.arrow (.var "c0_this") fld0)
        return ([], baseE)
      | .none => throw "unexpected 'this->' outside class method"
    | .call [fn] isG subArgs =>
      if let some flat ← resolveDirectCallSroaRet? ctx.sym fn then
        if ctx.forbidHoist then
          throw "SROA call field access cannot appear inside short-circuit or loop condition"
        registerDirectCallHelper ctx.sym fn
        let (hSub, subArgs') ←
          lowerSroaExprList ctx subArgs (expectedParamTysForCallee ctx.sym fn)
        let pfx ← freshTmp "sfld"
        let callStmts : List CppStmt := match flat with
          | [(sf0, t0)] => [.decl t0 s!"{pfx}__f_{sf0}" (.expr (.call [fn] isG subArgs'))]
          | _ =>
            let tgts := flat.map fun (sf, t) => CppCallTarget.decl t s!"{pfx}__f_{sf}"
            [.callStmt tgts [fn] isG subArgs']
        match resolveSroaFieldChain pfx flat chain with
        | some (fe, _) => return (hSub ++ callStmts, fe)
        | none => throw s!"cannot resolve SROA field '.{String.intercalate "." chain}'"
      let (h, b') ← lowerSroaExpr ctx base
      pure (h, .field b' fld)
    | _ =>
      let (h, b') ← lowerSroaExpr ctx base
      pure (h, .field b' fld)
  | .index a i =>
    let (ha, a') ← lowerSroaExpr ctx a
    let (hi, i') ← lowerSroaExpr ctx i
    pure (ha ++ hi, .index a' i')
  | .call [fn] isG args =>
    registerDirectCallHelper ctx.sym fn
    let (hs, args') ← lowerSroaExprList ctx args (expectedParamTysForCallee ctx.sym fn)
    pure (hs, .call [fn] isG args')
  | .methodCall obj meth args =>
    lowerMethodCallExpr ctx obj meth false args false
  | .arrowMethodCall ptr meth args =>
    lowerMethodCallExpr ctx ptr meth true args false
  | .tupleLit es =>
    let (hs, es') ← lowerSroaExprList ctx es
    pure (hs, .tupleLit es')
  | other =>
    throw s!"unlowered expression in ClassRaiiLower: {repr other}"

where
  lowerSroaExprList (ctx : SroaCtx) (es : List CppExpr)
      (expectedTys? : Option (List QualType) := none) :
      SroaM (List CppStmt × List CppExpr) := do
    let mut hs : List CppStmt := []
    let mut out : List CppExpr := []
    for (e, idx) in es.zipIdx do
      let expTy? := expectedTys?.bind (·[idx]?)
      let expSroa? := expTy?.bind (sroaFieldsOfValueQual? ctx.sym)
      match e with
      | .var nm =>
        if expSroa?.isSome then
          if let some sArgs := sroaArgExprsForValue ctx e then
            out := out ++ sArgs
            continue
        match ctx.lookupLocal nm with
        | some (.sroaLocal cls flat) =>
          if expTy?.isSome && expSroa?.isNone then
            throw s!"SROA local '{nm}' of class '{cls}' cannot be used as a single scalar value"
          out := out ++ (flat.map fun (sf, _) => CppExpr.var s!"{nm}__f_{sf}")
        | _ =>
          let (h, e') ← lowerSroaExpr ctx e
          hs := hs ++ h
          out := out ++ [e']
      | .call [fn] isG subArgs =>
        match (← resolveDirectCallSroaRet? ctx.sym fn) with
        | some flat =>
          registerDirectCallHelper ctx.sym fn
          let (hSub, subArgs') ←
            lowerSroaExprList ctx subArgs (expectedParamTysForCallee ctx.sym fn)
          hs := hs ++ hSub
          match flat with
          | [(_, t0)] =>
            let tmp ← freshTmp "sarg"
            hs := hs ++ [.decl t0 tmp (.expr (.call [fn] isG subArgs'))]
            out := out ++ [.var tmp]
          | _ =>
            let (tgts, vars) ← allocSroaTargets "sarg" flat
            hs := hs ++ [.callStmt tgts [fn] isG subArgs']
            out := out ++ vars
        | none =>
          let (h, e') ← lowerSroaExpr ctx e
          hs := hs ++ h
          out := out ++ [e']
      | .methodCall obj meth subArgs =>
        match methodCallSroaRet? ctx.sym meth with
        | some flat =>
          let (hM, vars) ← lowerMethodCallSroaRets ctx obj meth false subArgs flat
          hs := hs ++ hM
          out := out ++ vars
        | none =>
          let (h, e') ← lowerSroaExpr ctx e
          hs := hs ++ h
          out := out ++ [e']
      | .arrowMethodCall ptr meth subArgs =>
        match methodCallSroaRet? ctx.sym meth with
        | some flat =>
          let (hM, vars) ← lowerMethodCallSroaRets ctx ptr meth true subArgs flat
          hs := hs ++ hM
          out := out ++ vars
        | none =>
          let (h, e') ← lowerSroaExpr ctx e
          hs := hs ++ h
          out := out ++ [e']
      | .ternary cond thn els =>
        if let (some expPt, some (_, flat)) := (expTy?, expSroa?) then
          if ctx.forbidHoist then
            throw "SROA ternary cannot appear inside short-circuit or loop condition"
          let (hc, cond') ← lowerSroaExpr ctx cond
          let mut decls : List CppStmt := []
          let mut lvals : List CppLVal := []
          let mut vars : List CppExpr := []
          for (_, t) in flat do
            let tmp ← freshTmp "sarg"
            decls := decls ++ [.decl t tmp .zeroInit]
            lvals := lvals ++ [.var tmp]
            vars := vars ++ [.var tmp]
          let (ht, ts') ← lowerSroaExprList ctx [thn] (some [expPt])
          let (he, es') ← lowerSroaExprList ctx [els] (some [expPt])
          let tAssigns := (lvals.zip ts').map fun (lv, v) => CppStmt.assign lv none v
          let eAssigns := (lvals.zip es').map fun (lv, v) => CppStmt.assign lv none v
          hs := hs ++ hc ++ decls ++
            [.ifStmt cond' (.block (ht ++ tAssigns)) (some (.block (he ++ eAssigns)))]
          out := out ++ vars
        else
          let (h, e') ← lowerSroaExpr ctx e
          hs := hs ++ h
          out := out ++ [e']
      | _ =>
        if let some (clsCanon, flat) := expSroa? then
          if let some sArgs := sroaArgExprsForValue ctx e then
            out := out ++ sArgs
            continue
          let (h, e') ← lowerSroaExpr ctx e
          let (hb, key) ← hoistSroaSourceOnce ctx clsCanon e'
          hs := hs ++ h ++ hb
          out := out ++ (flat.map fun (sf, _) => fieldAccessFromSroaKey key sf)
        else
          let (h, e') ← lowerSroaExpr ctx e
          hs := hs ++ h
          out := out ++ [e']
    pure (hs, out)

  lowerMethodCallSroaRets (ctx : SroaCtx) (recv : CppExpr) (methMangled : String)
      (isArrow : Bool) (args : List CppExpr) (retFlat : List (String × QualType)) :
      SroaM (List CppStmt × List CppExpr) := do
    let some (clsCanon, mi) := findMethodByMangled ctx.sym methMangled
      | throw s!"unknown method '{methMangled}' in ClassRaiiLower"
    let some ci := ctx.sym.classes.get? clsCanon
      | throw s!"unknown class '{clsCanon}' in ClassRaiiLower"
    let mut retTgts : List CppCallTarget := []
    let mut retVars : List CppExpr := []
    for (_, t) in retFlat do
      let tmp ← freshTmp "sarg"
      retTgts := retTgts ++ [.decl t tmp]
      retVars := retVars ++ [.var tmp]
    let paramTys := some (mi.params.map (·.ty))
    if !mi.isStatic && !mi.isConst then
      if isArrow && recv == .thisExpr then
        match ctx.thisRep with
        | .regThis _ =>
          let (hArgs, args') ← lowerSroaExprList ctx args paramTys
          requestHelper (.methodVal clsCanon mi.mangledName)
          let fn := s!"{mi.mangledName}__val"
          let upd := CppStmt.callStmt (.lval (.var "c0_this") :: retTgts) [fn] true
            (.var "c0_this" :: args')
          return (hArgs ++ [upd], retVars)
        | .sroaThis _ sFlat =>
          let (hArgs, args') ← lowerSroaExprList ctx args paramTys
          requestHelper (.methodSroa clsCanon mi.mangledName)
          let fn := s!"{mi.mangledName}__sroa"
          let sVars := sFlat.map fun (sf, _) => s!"c0_this__f_{sf}"
          let selfTgts := sVars.map fun v => CppCallTarget.lval (.var v)
          let upd := CppStmt.callStmt (selfTgts ++ retTgts) [fn] true
            ((sVars.map CppExpr.var) ++ args')
          return (hArgs ++ [upd], retVars)
        | _ => pure ()
      if !isArrow then
        if let some (pfx, _, sFlat) := findSroaReceiver ctx recv then
          let (hArgs, args') ← lowerSroaExprList ctx args paramTys
          requestHelper (.methodSroa clsCanon mi.mangledName)
          let fn := s!"{mi.mangledName}__sroa"
          let sVars := sFlat.map fun (sf, _) => s!"{pfx}__f_{sf}"
          let selfTgts := sVars.map fun v => CppCallTarget.lval (.var v)
          let upd := CppStmt.callStmt (selfTgts ++ retTgts) [fn] true
            ((sVars.map CppExpr.var) ++ args')
          return (hArgs ++ [upd], retVars)
        if (ci.kind matches .regHandle _) && !isMemBackedExpr ctx recv then
          if let .var rNm := recv then
            let (hArgs, args') ← lowerSroaExprList ctx args paramTys
            requestHelper (.methodVal clsCanon mi.mangledName)
            let fn := s!"{mi.mangledName}__val"
            let upd := CppStmt.callStmt (.lval (.var rNm) :: retTgts) [fn] true
              (.var rNm :: args')
            return (hArgs ++ [upd], retVars)
    let (hM, callE) ← lowerMethodCallExpr ctx recv methMangled isArrow args false
    match callE with
    | .call fn isG cArgs =>
      match retFlat, retVars with
      | [(_, t0)], [.var v0] =>
        pure (hM ++ [.decl t0 v0 (.expr (.call fn isG cArgs))], [.var v0])
      | _, _ =>
        pure (hM ++ [.callStmt retTgts fn isG cArgs], retVars)
    | _ => throw "internal error lowering SROA-returning method call"

  lowerMethodCallExpr (ctx : SroaCtx) (recv : CppExpr) (methMangled : String)
      (isArrow : Bool) (args : List CppExpr) (discardRet : Bool) :
      SroaM (List CppStmt × CppExpr) := do
    let expMethodParams? : Option (List QualType) :=
      if (parseVirtDtorDispatchTag? methMangled).isSome ||
          (findClassByDtorMangled ctx.sym methMangled).isSome then
        some []
      else
        let mKey := match parseVirtDispatchTag? methMangled with
          | some (_, realMangled) => realMangled
          | none => methMangled
        (findMethodByMangled ctx.sym mKey).map fun (_, mi) => mi.params.map (·.ty)
    let (hArgs, args') ← lowerSroaExprList ctx args expMethodParams?
    -- 0a. Dynamic virtual destructor dispatch (`p->~Base()`, `obj.~Base()`, `Base::destroy(p)`)
    if let some recvCls := parseVirtDtorDispatchTag? methMangled then
      let (hR, rawPtr) ←
        if isArrow then
          if recv == .thisExpr then pure ([], .var "c0_this")
          else lowerSroaExpr ctx recv
        else
          let (hO, o') ← lowerSroaExpr ctx recv
          pure (hO, .unary .addrOf o')
      return ← finishVirtDtorCall ctx recvCls hR hArgs rawPtr
    -- 0b. Dynamic virtual method dispatch (`p->vmethod(...)`, `ref.vmethod(...)`, `this->vmethod`)
    if let some (recvCls, realMangled) := parseVirtDispatchTag? methMangled then
      let (hR, rawPtr) ←
        if isArrow then
          if recv == .thisExpr then pure ([], .var "c0_this")
          else lowerSroaExpr ctx recv
        else
          let (hO, o') ← lowerSroaExpr ctx recv
          pure (hO, .unary .addrOf o')
      return ← finishVirtMethodCall ctx recvCls realMangled hR hArgs rawPtr args'
    -- 1. Destructor call (inserted by Pass 4 `insertRaiiDtors` or static `p->~Cls()`)
    if let some dtorCls := findClassByDtorMangled ctx.sym methMangled then
      if isArrow then
        let (hR, p') ←
          if recv == .thisExpr then pure ([], .var "c0_this")
          else lowerSroaExpr ctx recv
        requestHelper (.dtorMem dtorCls)
        return (hR ++ hArgs, .call [s!"{dtorCls}__dtor__mem"] true [p'])
      if let some (pfx, _, flat) := findSroaReceiver ctx recv then
        requestHelper (.dtorSroa dtorCls)
        let fArgs := flat.map fun (sf, _) => CppExpr.var s!"{pfx}__f_{sf}"
        return (hArgs, .call [s!"{dtorCls}__dtor__sroa"] true fArgs)
      -- Subobject inside `memThis` (`this->sub`)
      match recv, ctx.thisRep with
      | .arrow .thisExpr fld, .memThis _ =>
        requestHelper (.dtorMem dtorCls)
        return (hArgs, .call [s!"{dtorCls}__dtor__mem"] true
          [.unary .addrOf (.arrow (.var "c0_this") fld)])
      | .arrow .thisExpr fld, .sroaThis _ _ =>
        -- Single `.regHandle` subobject inside `.sroaThis`
        requestHelper (.dtorVal dtorCls)
        return (hArgs, .call [s!"{dtorCls}__dtor__val"] true [.var s!"c0_this__f_{fld}"])
      | _, _ =>
        let (hR, o') ← lowerSroaExpr ctx recv
        let dtorIsMem :=
          ((ctx.sym.classes.get? dtorCls).map (·.kind) == some .memOnly) ||
          isMemBackedExpr ctx recv ||
          (recv matches .index _ _)
        if dtorIsMem then
          requestHelper (.dtorMem dtorCls)
          return (hR ++ hArgs, .call [s!"{dtorCls}__dtor__mem"] true [.unary .addrOf o'])
        else
          requestHelper (.dtorVal dtorCls)
          return (hR ++ hArgs, .call [s!"{dtorCls}__dtor__val"] true [o'])
    -- 2. Regular method call
    let some (clsCanon, mi) := findMethodByMangled ctx.sym methMangled
      | throw s!"unknown method '{methMangled}' in ClassRaiiLower"
    let some ci := ctx.sym.classes.get? clsCanon
      | throw s!"unknown class '{clsCanon}' in ClassRaiiLower"
    if mi.isStatic then
      return (hArgs, .call [mi.mangledName] true args')
    -- 2a. `this->m(...)` inside a method/ctor/dtor
    if isArrow && recv == .thisExpr then
      return ← emitThisMethodCall ctx clsCanon ci mi hArgs args' discardRet
    -- 2b. SROA local, SROA subobject, or rvalue SROA temporary receiver (`obj.m(...)`)
    if !isArrow then
      if let some (pfx, _, flat) := findSroaReceiver ctx recv then
        return ← emitSroaMethodCall ctx pfx clsCanon flat mi hArgs args' discardRet
      if let .sroa flat := ci.kind then
        if mi.isConst then
          if let .call [fn] isG subArgs := recv then
            let (hSub, subArgs') ←
              lowerSroaExprList ctx subArgs (expectedParamTysForCallee ctx.sym fn)
            if fn.endsWith "__sroa" then
              let stem := (fn.dropEnd 6).toString
              requestHelper (.ctorSroa clsCanon stem)
            else
              registerDirectCallHelper ctx.sym fn
            let pfx ← freshTmp "srecv"
            let hoistDecl : List CppStmt := match flat with
              | [(sf0, t0)] => [.decl t0 s!"{pfx}__f_{sf0}" (.expr (.call [fn] isG subArgs'))]
              | _ => [.callStmt (flat.map fun (sf, t) => .decl t s!"{pfx}__f_{sf}")
                        [fn] isG subArgs']
            return ← emitSroaMethodCall ctx pfx clsCanon flat mi (hSub ++ hoistDecl ++ hArgs)
              args' discardRet
    -- 2c. `.regHandle` class
    if ci.kind matches .regHandle _ then
      if mi.isConst then
        let useMem := methodUsesMemThis ctx.sym ci mi
        if !useMem then
          if isArrow then
            let (hR, p') ← lowerSroaExpr ctx recv
            return (hR ++ hArgs, .call [mi.mangledName] true (.unary .deref p' :: args'))
          else
            let (hR, o') ← lowerSroaExpr ctx recv
            return (hR ++ hArgs, .call [mi.mangledName] true (o' :: args'))
        else
          if isArrow then
            let (hR, p') ← lowerSroaExpr ctx recv
            return (hR ++ hArgs, .call [mi.mangledName] true (p' :: args'))
          else if isMemBackedExpr ctx recv then
            let (hR, o') ← lowerSroaExpr ctx recv
            return (hR ++ hArgs, .call [mi.mangledName] true (.unary .addrOf o' :: args'))
          else
            let (hR, o') ← lowerSroaExpr ctx recv
            requestHelper (.methodCVal clsCanon mi.mangledName)
            return (hR ++ hArgs, .call [s!"{mi.mangledName}__cval"] true (o' :: args'))
      else
        if isArrow then
          let (hR, p') ← lowerSroaExpr ctx recv
          return (hR ++ hArgs, .call [mi.mangledName] true (p' :: args'))
        else if isMemBackedExpr ctx recv then
          let (hR, o') ← lowerSroaExpr ctx recv
          return (hR ++ hArgs, .call [mi.mangledName] true (.unary .addrOf o' :: args'))
        else match recv with
          | .var nm =>
            return ← emitMutRegCall ctx nm clsCanon mi hArgs args' discardRet
          | .arrow .thisExpr fld =>
            match ctx.thisRep with
            | .sroaThis _ _ =>
              return ← emitMutRegCall ctx s!"c0_this__f_{fld}" clsCanon mi hArgs args' discardRet
            | .memThis _ =>
              return (hArgs, .call [mi.mangledName] true
                (.unary .addrOf (.arrow (.var "c0_this") fld) :: args'))
            | _ =>
              throw s!"cannot call mutating method '{mi.methodName}' on nested register field"
          | _ =>
            throw s!"cannot call mutating method '{mi.methodName}' on non-local register value"
    -- 2d. Memory-backed `.sroa` or `.memOnly` receiver
    if isArrow then
      let (hR, p') ← lowerSroaExpr ctx recv
      return (hR ++ hArgs, .call [mi.mangledName] true (p' :: args'))
    else
      let (hR, o') ← lowerSroaExpr ctx recv
      return (hR ++ hArgs, .call [mi.mangledName] true (.unary .addrOf o' :: args'))

/-- Lower an assignable `CppLVal`, returning `(hoistedStmts, loweredLVal)`. -/
private partial def lowerSroaLVal (ctx : SroaCtx) (lv : CppLVal) :
    SroaM (List CppStmt × CppLVal) := do
  match lv with
  | .var nm => pure ([], .var nm)
  | .deref p =>
    let (h, p') ← lowerSroaExpr ctx p
    pure (h, .deref p')
  | .arrow .thisExpr fld =>
    match ctx.thisRep with
    | .memThis _ => pure ([], .arrow (.var "c0_this") fld)
    | .regThis _ => pure ([], .dot (.var "c0_this") fld)
    | .sroaThis _ flat =>
      match resolveSroaFieldChain "c0_this" flat [fld] with
      | some (_, flv) => pure ([], flv)
      | none => throw s!"cannot assign SROA field 'this->{fld}'"
    | .none => throw "unexpected 'this->' in assignment"
  | .arrow p fld =>
    let (h, p') ← lowerSroaExpr ctx p
    pure (h, .arrow p' fld)
  | .index a i =>
    let (ha, a') ← lowerSroaExpr ctx a
    let (hi, i') ← lowerSroaExpr ctx i
    pure (ha ++ hi, .index a' i')
  | .dot base fld =>
    let (root, chain) := collectCppLValChain base [fld]
    match root with
    | .var nm =>
      match ctx.lookupLocal nm with
      | some (.sroaLocal _ flat) =>
        match resolveSroaFieldChain nm flat chain with
        | some (_, flv) => return ([], flv)
        | none => throw s!"cannot assign SROA field '{nm}.{String.intercalate "." chain}'"
      | _ =>
        let (h, b') ← lowerSroaLVal ctx base
        pure (h, .dot b' fld)
    | .arrow .thisExpr fld0 =>
      match ctx.thisRep with
      | .sroaThis _ flat =>
        match resolveSroaFieldChain "c0_this" flat (fld0 :: chain) with
        | some (_, flv) => return ([], flv)
        | none => throw s!"cannot assign SROA subobject field 'this->{fld0}'"
      | .regThis _ =>
        let res := chain.foldl (fun acc f => .dot acc f) (.dot (.var "c0_this") fld0)
        return ([], res)
      | .memThis _ =>
        let res := chain.foldl (fun acc f => .dot acc f) (.arrow (.var "c0_this") fld0)
        return ([], res)
      | .none => throw "unexpected 'this->' in assignment"
    | _ =>
      let (h, b') ← lowerSroaLVal ctx base
      pure (h, .dot b' fld)
  | .exprDot base fld =>
    let (h, b') ← lowerSroaExpr ctx base
    pure (h, .exprDot b' fld)

private partial def emitSroaToLVals (ctx : SroaCtx) (clsCanon : String)
    (flat : List (String × QualType)) (dstLVals : List CppLVal)
    (rhs : CppExpr) : SroaM (List CppStmt) := do
  match rhs with
  | .call [fn] isG args =>
    if fn.endsWith "__sroa" then
      let stem := (fn.dropEnd 6).toString
      requestHelper (.ctorSroa clsCanon stem)
    else
      registerDirectCallHelper ctx.sym fn
    let (h, args') ←
      lowerSroaExpr.lowerSroaExprList ctx args (expectedParamTysForCallee ctx.sym fn)
    match dstLVals with
    | [lv0] =>
      pure (h ++ [.assign lv0 none (.call [fn] isG args')])
    | _ =>
      let tgts := dstLVals.map CppCallTarget.lval
      pure (h ++ [.callStmt tgts [fn] isG args'])
  | .ternary cond thn els =>
    let (hc, cond') ← lowerSroaExpr ctx cond
    let ts ← emitSroaToLVals ctx clsCanon flat dstLVals thn
    let es ← emitSroaToLVals ctx clsCanon flat dstLVals els
    pure (hc ++ [.ifStmt cond' (.block ts) (some (.block es))])
  | _ =>
    let clsQt := QualType.plain (.structTag [clsCanon] false)
    let (h, vals) ← lowerSroaExpr.lowerSroaExprList ctx [rhs] (some [clsQt])
    let stmts := (dstLVals.zip vals).map fun (lv, v) => CppStmt.assign lv none v
    pure (h ++ stmts)

private def wrapIfMulti : List CppStmt → CppStmt
  | [] => .empty
  | [s] => s
  | ss => .block ss

private partial def lowerSroaStmtList (ctx : SroaCtx) (ss : List CppStmt) :
    SroaM (List CppStmt × SroaCtx) := do
  let mut cur := ctx
  let mut out : List CppStmt := []
  for s in ss do
    let (ls, next) ← lowerSroaStmt cur s
    cur := next
    out := out ++ ls
  pure (out, cur)
where
  lowerSroaStmt (ctx : SroaCtx) (s : CppStmt) : SroaM (List CppStmt × SroaCtx) := do
    match s with
    | .empty | .usingStmt _ => pure ([], ctx)
    | .block ss =>
      let (ss', _) ← lowerSroaStmtList ctx ss
      pure ([.block ss'], ctx)
    | .decl ty nm init =>
      let isMemRef := match ty.ty with
        | .ref inner =>
          if !inner.isConst then true
          else match init with
            | .expr e =>
              (isMemBackedExpr ctx e && !isConstTableExpr ctx.sym e) ||
                refAbiOf ctx.sym true false inner.ty == .memPtr
            | _ => refAbiOf ctx.sym inner.isConst false inner.ty == .memPtr
        | _ => false
      if !ty.isRef then
        if let some clsCanon := classNameOfQualType? ctx.sym ty then
          if let some ci := ctx.sym.classes.get? clsCanon then
            match ci.kind with
            | .memOnly =>
              return ← lowerMemOnlyLocalDecl ctx clsCanon ty nm init
            | .sroa flat =>
              if ctx.forceMemLocals.contains nm then
                return ← lowerMemOnlyLocalDecl ctx clsCanon ty nm init
              return ← lowerSroaLocalDecl ctx clsCanon flat nm init
            | .regHandle _ =>
              if ctx.forceMemLocals.contains nm then
                return ← lowerMemOnlyLocalDecl ctx clsCanon ty nm init
              return ← lowerRegHandleLocalDecl ctx clsCanon ty nm init
      if let .array elem (some n) := ty.ty then
        if let .ctorArgs [.call [ctorMangled] _ args] := init then
          if let some clsCanon := classNameOfQualType? ctx.sym elem then
            requestHelper (.ctorMem clsCanon ctorMangled)
            let ctorExp := (findCtorByMangled ctx.sym ctorMangled).map fun (_, ci) =>
              ci.params.map (·.ty)
            let (h, args') ← lowerSroaExpr.lowerSroaExprList ctx args ctorExp
            let idxNm ← freshTmp "acidx"
            let u64Ty := QualType.plain CppType.u64
            let initIdx := CppStmt.decl u64Ty idxNm (.expr (.intLit 0 .ull true))
            let condE := CppExpr.binary .lt (.var idxNm) (.intLit (Int.ofNat n) .ull true)
            let stepS := CppStmt.incDec (.var idxNm) true
            let elemPtr := CppExpr.unary .addrOf (.index (.var nm) (.var idxNm))
            let callCtor := CppStmt.callStmt [] [s!"{ctorMangled}__mem"] true (elemPtr :: args')
            let loop := CppStmt.forStmt (some initIdx) (some condE) (some stepS) (.block [callCtor])
            return (h ++ [.decl ty nm .zeroInit, loop], ctx.pushLocal nm (.scalar ty true))
      match init with
      | .zeroInit =>
        pure ([.decl ty nm .zeroInit], ctx.pushLocal nm (.scalar ty isMemRef))
      | .expr e =>
        let (h, e') ← lowerSroaExpr ctx e
        pure (h ++ [.decl ty nm (.expr e')], ctx.pushLocal nm (.scalar ty isMemRef))
      | .ctorArgs _ =>
        throw s!"unexpected constructor init on non-class variable '{nm}'"
    | .assign lv op? rhs =>
      -- Handle whole-object assignment on `.sroaLocal` or `.memLocal`
      if op?.isNone then
        if let .var nm := lv then
          if let some (.sroaLocal clsCanon flat) := ctx.lookupLocal nm then
            return ← lowerSroaAssign ctx nm clsCanon flat rhs
          if let some (.memLocal clsCanon _) := ctx.lookupLocal nm then
            return ← lowerMemOnlyAssign ctx nm clsCanon rhs
        if let .var rNm := rhs then
          if let some (.sroaLocal clsCanon flat) := ctx.lookupLocal rNm then
            let (hlv, lv') ← lowerSroaLVal ctx lv
            let pTmp ← freshTmp "srda"
            let ptrTy := QualType.plain (.ptr (QualType.plain (.structTag [clsCanon] false)))
            let dstPtrE := match lv' with
              | .deref p => p
              | _ => .unary .addrOf (regDotLValToExpr lv')
            let dstLVals := flat.map fun (sf, _) =>
              match sf.splitOn "__f_" with
              | [] => .deref (.var pTmp)
              | f0 :: rest => rest.foldl (fun acc f => .dot acc f) (.arrow (.var pTmp) f0)
            let stmts ← emitSroaToLVals ctx clsCanon flat dstLVals rhs
            return (hlv ++ [.decl ptrTy pTmp (.expr dstPtrE)] ++ stmts, ctx)
      let (hlv, lv') ← lowerSroaLVal ctx lv
      let (hr, r') ← lowerSroaExpr ctx rhs
      if let some bop := op? then
        if isRegLocalDotLVal ctx lv' then
          let rd := regDotLValToExpr lv'
          return (hlv ++ hr ++ [.assign lv' none (.binary bop rd r')], ctx)
      pure (hlv ++ hr ++ [.assign lv' op? r'], ctx)
    | .incDec lv isInc =>
      let (hlv, lv') ← lowerSroaLVal ctx lv
      if isRegLocalDotLVal ctx lv' then
        let rd := regDotLValToExpr lv'
        let op := if isInc then BinOp.add else BinOp.sub
        return (hlv ++ [.assign lv' none (.binary op rd (.intLit 1 .none true))], ctx)
      pure (hlv ++ [.incDec lv' isInc], ctx)
    | .exprStmt e =>
      match e with
      | .methodCall obj meth args =>
        let (h, e') ← lowerSroaExpr.lowerMethodCallExpr ctx obj meth false args true
        match e' with
        | .call fn isG as => pure (h ++ [.callStmt [] fn isG as], ctx)
        | _ => pure (h, ctx)
      | .arrowMethodCall ptr meth args =>
        let (h, e') ← lowerSroaExpr.lowerMethodCallExpr ctx ptr meth true args true
        match e' with
        | .call fn isG as => pure (h ++ [.callStmt [] fn isG as], ctx)
        | _ => pure (h, ctx)
      | _ =>
        let (h, e') ← lowerSroaExpr ctx e
        match e' with
        | .call fn isG as => pure (h ++ [.callStmt [] fn isG as], ctx)
        | _ => pure (h, ctx)
    | .callStmt tgts [fn] isG args =>
      registerDirectCallHelper ctx.sym fn
      let (hArgs, args') ←
        lowerSroaExpr.lowerSroaExprList ctx args (expectedParamTysForCallee ctx.sym fn)
      let mut hTgts : List CppStmt := []
      let mut tgts' : List CppCallTarget := []
      let mut next := ctx
      for t in tgts do
        match t with
        | .discard => tgts' := tgts' ++ [.discard]
        | .decl dty nm =>
          tgts' := tgts' ++ [.decl dty nm]
          next := next.pushLocal nm (.scalar dty false)
        | .lval lv =>
          let (hl, lv') ← lowerSroaLVal ctx lv
          hTgts := hTgts ++ hl
          tgts' := tgts' ++ [.lval lv']
      pure (hArgs ++ hTgts ++ [.callStmt tgts' [fn] isG args'], next)
    | .callStmt _ fn _ _ =>
      throw s!"unlowered qualified call statement '{String.intercalate "::" fn}'"
    | .ifStmt c t e? =>
      let (hc, c') ← lowerSroaExpr ctx c
      let (ts, _) ← lowerSroaStmt ctx t
      let es? ← match e? with
        | some e => let (es, _) ← lowerSroaStmt ctx e; pure (some (wrapIfMulti es))
        | none => pure none
      pure (hc ++ [.ifStmt c' (wrapIfMulti ts) es?], ctx)
    | .whileStmt c b =>
      let (hc, c') ← lowerSroaExpr { ctx with forbidHoist := true } c
      let (bs, _) ← lowerSroaStmt ctx b
      pure (hc ++ [.whileStmt c' (wrapIfMulti bs)], ctx)
    | .doWhileStmt b c =>
      let (bs, _) ← lowerSroaStmt ctx b
      let (hc, c') ← lowerSroaExpr { ctx with forbidHoist := true } c
      pure (hc ++ [.doWhileStmt (wrapIfMulti bs) c'], ctx)
    | .forStmt i? c? st? b =>
      let (initStmts, forCtx, mustHoistInit) ← match i? with
        | none => pure ([], ctx, false)
        | some (.block ss) =>
          let (ss', fc) ← lowerSroaStmtList ctx ss
          let needH := ss'.any fun | .callStmt _ _ _ _ => true | _ => false
          pure (ss', fc, needH || ss'.length > 1)
        | some initS =>
          let (ss', fc) ← lowerSroaStmt ctx initS
          let needH := ss'.any fun | .callStmt _ _ _ _ => true | _ => false
          pure (ss', fc, needH || ss'.length > 1)
      let c'? ← c?.mapM fun c => do
        let (_, c') ← lowerSroaExpr { forCtx with forbidHoist := true } c
        pure c'
      let st'? ← match st? with
        | some st =>
          let (sts, _) ← lowerSroaStmt forCtx st
          pure (some (wrapIfMulti sts))
        | none => pure none
      let (bs, _) ← lowerSroaStmt forCtx b
      if mustHoistInit then
        pure ([.block (initStmts ++ [.forStmt none c'? st'? (wrapIfMulti bs)])], ctx)
      else
        let ci? := match initStmts with | [] => none | [x] => some x | xs => some (.block xs)
        pure ([.forStmt ci? c'? st'? (wrapIfMulti bs)], ctx)
    | .switchStmt scrut arms =>
      let (hs, s') ← lowerSroaExpr ctx scrut
      let arms' ← arms.mapM fun arm => do
        let (b', _) ← lowerSroaStmtList ctx arm.body
        pure { arm with body := b' }
      pure (hs ++ [.switchStmt s' arms'], ctx)
    | .breakStmt => pure ([.breakStmt], ctx)
    | .continueStmt => pure ([.continueStmt], ctx)
    | .retStmt vals =>
      let pfx := ctx.retRewrite.getD []
      if let [v] := vals then
        if let .call [fn] isG subArgs := v then
          if let some flat ← resolveDirectCallSroaRet? ctx.sym fn then
            registerDirectCallHelper ctx.sym fn
            let (hSub, subArgs') ←
              lowerSroaExpr.lowerSroaExprList ctx subArgs (expectedParamTysForCallee ctx.sym fn)
            match pfx, flat with
            | [], [(_, _)] =>
              return (hSub ++ [.retStmt [.call [fn] isG subArgs']], ctx)
            | _, _ =>
              let (tgts, vars) ← allocSroaTargets "sret" flat
              return (hSub ++ [.callStmt tgts [fn] isG subArgs', .retStmt (pfx ++ vars)], ctx)
      let retExpTys? : Option (List QualType) := ctx.retTy.map fun rt =>
        match rt.ty with
        | .tuple ts => ts
        | _ => List.replicate vals.length rt
      let (hs, vals') ← lowerSroaExpr.lowerSroaExprList ctx vals retExpTys?
      pure (hs ++ [.retStmt (pfx ++ vals')], ctx)
    | .gotoStmt lbl => pure ([.gotoStmt lbl], ctx)
    | .labelStmt lbl inner =>
      let (ls, next) ← lowerSroaStmt ctx inner
      match ls with
      | [] => pure ([.labelStmt lbl .empty], next)
      | s0 :: rest => pure (.labelStmt lbl s0 :: rest, next)
    | .assumeStmt c =>
      let (hc, c') ← lowerSroaExpr ctx c
      pure (hc ++ [.assumeStmt c'], ctx)
    | .checkStmt c ln =>
      let (hc, c') ← lowerSroaExpr ctx c
      pure (hc ++ [.checkStmt c' ln], ctx)
    | .assertStmt c ln =>
      let (hc, c') ← lowerSroaExpr ctx c
      pure (hc ++ [.assertStmt c' ln], ctx)
    | .staticAssertStmt c msg =>
      let (hc, c') ← lowerSroaExpr ctx c
      pure (hc ++ [.staticAssertStmt c' msg], ctx)
    | other =>
      throw s!"unlowered statement in ClassRaiiLower: {repr other}"

  lowerRegHandleLocalDecl (ctx : SroaCtx) (clsCanon : String) (ty : QualType) (nm : String)
      (init : CppInitVal) : SroaM (List CppStmt × SroaCtx) := do
    let next := ctx.pushLocal nm (.scalar ty false)
    match init with
    | .zeroInit => pure ([.decl ty nm .zeroInit], next)
    | .expr e =>
      let (h, e') ← lowerSroaExpr ctx e
      pure (h ++ [.decl ty nm (.expr e')], next)
    | .ctorArgs [.call [ctorMangled] _ args] =>
      requestHelper (.ctorVal clsCanon ctorMangled)
      let ctorExp := (findCtorByMangled ctx.sym ctorMangled).map fun (_, ci) =>
        ci.params.map (·.ty)
      let (h, args') ← lowerSroaExpr.lowerSroaExprList ctx args ctorExp
      pure (h ++ [.decl ty nm (.expr (.call [s!"{ctorMangled}__val"] true args'))], next)
    | .ctorArgs _ =>
      throw s!"malformed constructor args for register handle '{nm}'"

  lowerSroaLocalDecl (ctx : SroaCtx) (clsCanon : String) (flat : List (String × QualType))
      (nm : String) (init : CppInitVal) : SroaM (List CppStmt × SroaCtx) := do
    let next := ctx.pushLocal nm (.sroaLocal clsCanon flat)
    let emitCtorCall (ctorMangled : String) (args : List CppExpr) :
        SroaM (List CppStmt × SroaCtx) := do
      requestHelper (.ctorSroa clsCanon ctorMangled)
      let ctorExp := (findCtorByMangled ctx.sym ctorMangled).map fun (_, ci) =>
        ci.params.map (·.ty)
      let (h, args') ← lowerSroaExpr.lowerSroaExprList ctx args ctorExp
      let fn := s!"{ctorMangled}__sroa"
      match flat with
      | [(sf0, t0)] =>
        pure (h ++ [.decl t0 s!"{nm}__f_{sf0}" (.expr (.call [fn] true args'))], next)
      | _ =>
        let tgts := flat.map fun (sf, t) => CppCallTarget.decl t s!"{nm}__f_{sf}"
        pure (h ++ [.callStmt tgts [fn] true args'], next)
    match init with
    | .zeroInit =>
      let decls := flat.map fun (sf, t) => CppStmt.decl t s!"{nm}__f_{sf}" .zeroInit
      pure (decls, next)
    | .ctorArgs [.call [ctorMangled] _ args] =>
      emitCtorCall ctorMangled args
    | .expr (.call [fn] isG args) =>
      if fn.endsWith "__sroa" then
        let stem := (fn.dropEnd 6).toString
        emitCtorCall stem args
      else
        registerDirectCallHelper ctx.sym fn
        let (h, args') ←
          lowerSroaExpr.lowerSroaExprList ctx args (expectedParamTysForCallee ctx.sym fn)
        match flat with
        | [(sf0, t0)] =>
          pure (h ++ [.decl t0 s!"{nm}__f_{sf0}" (.expr (.call [fn] isG args'))], next)
        | _ =>
          let tgts := flat.map fun (sf, t) => CppCallTarget.decl t s!"{nm}__f_{sf}"
          pure (h ++ [.callStmt tgts [fn] isG args'], next)
    | .expr (.methodCall obj meth args) =>
      let (hM, vars) ← lowerSroaExpr.lowerMethodCallSroaRets ctx obj meth false args flat
      let decls := (flat.zip vars).map fun ((sf, t), ve) =>
        CppStmt.decl t s!"{nm}__f_{sf}" (.expr ve)
      pure (hM ++ decls, next)
    | .expr (.arrowMethodCall ptr meth args) =>
      let (hM, vars) ← lowerSroaExpr.lowerMethodCallSroaRets ctx ptr meth true args flat
      let decls := (flat.zip vars).map fun ((sf, t), ve) =>
        CppStmt.decl t s!"{nm}__f_{sf}" (.expr ve)
      pure (hM ++ decls, next)
    | .expr (.var srcNm) =>
      match ctx.lookupLocal srcNm with
      | some (.sroaLocal _ _) =>
        let decls := flat.map fun (sf, t) =>
          CppStmt.decl t s!"{nm}__f_{sf}" (.expr (.var s!"{srcNm}__f_{sf}"))
        pure (decls, next)
      | some (.scalar _ true) | some (.memLocal _ _) =>
        let decls := flat.map fun (sf, t) =>
          CppStmt.decl t s!"{nm}__f_{sf}" (.expr (fieldAccessFromSroaKey (.var srcNm) sf))
        pure (decls, next)
      | _ => throw s!"cannot initialize SROA local '{nm}' from '{srcNm}'"
    | .expr srcE =>
      let decls := flat.map fun (sf, t) => CppStmt.decl t s!"{nm}__f_{sf}" .zeroInit
      let dstLVals := flat.map fun (sf, _) => CppLVal.var s!"{nm}__f_{sf}"
      let stmts ← emitSroaToLVals ctx clsCanon flat dstLVals srcE
      pure (decls ++ stmts, next)
    | .ctorArgs _ =>
      throw s!"malformed constructor args for SROA local '{nm}'"

  lowerSroaAssign (ctx : SroaCtx) (nm clsCanon : String) (flat : List (String × QualType))
      (rhs : CppExpr) : SroaM (List CppStmt × SroaCtx) := do
    let dstLVals := flat.map fun (sf, _) => CppLVal.var s!"{nm}__f_{sf}"
    let stmts ← emitSroaToLVals ctx clsCanon flat dstLVals rhs
    pure (stmts, ctx)

  copyMemOnlyFields (sym : SymbolTable) (dstLv : CppLVal) (srcE : CppExpr)
      (qt : QualType) (fuel : Nat := 16) : Except String (List CppStmt) := do
    if fuel == 0 then return []
    match classNameOfQualType? sym qt with
    | some subCls =>
      let some subCi := sym.classes.get? subCls
        | throw s!"unknown class '{subCls}' in copyMemOnlyFields"
      if subCi.isUnion then
        let isRegSz :=
          subCi.sizeBytes == 1 || subCi.sizeBytes == 2 ||
          subCi.sizeBytes == 4 || subCi.sizeBytes == 8
        let hasF64 := subCi.fields.any fun f => qualTypeHasF64 sym f.ty
        let hasArr := subCi.fields.any fun f => f.ty.ty matches .array _ _
        if isRegSz && !hasF64 && !hasArr then
          return [CppStmt.assign dstLv none srcE]
        else
          throw s!"by-value copy of >8B or non-scalar union '{subCls}' is unsupported"
      let mut out : List CppStmt := []
      for fi in subCi.fields do
        let sub ← copyMemOnlyFields sym (.dot dstLv fi.name) (.field srcE fi.name)
          fi.ty (fuel - 1)
        out := out ++ sub
      return out
    | none =>
      match qt.ty with
      | .array elem (some n) =>
        let mut out : List CppStmt := []
        for i in [:n] do
          let idxE := CppExpr.intLit (Int.ofNat i) .ull true
          let sub ← copyMemOnlyFields sym (.index (regDotLValToExpr dstLv) idxE)
            (.index srcE idxE) elem (fuel - 1)
          out := out ++ sub
        return out
      | .array _ none =>
        throw "cannot copy flexible array member"
      | _ =>
        return [CppStmt.assign dstLv none srcE]

  lowerMemOnlyCopyStmts (ctx : SroaCtx) (dstNm clsCanon : String) (rhs : CppExpr) :
      SroaM (List CppStmt) := do
    let kind? : Option ClassKind := (ctx.sym.classes.get? clsCanon).map (·.kind)
    if let some (.sroa flat) := kind? then
      let dstLVals := flat.map fun (sf, _) => lvalFromSroaKey (.var dstNm) sf
      return ← emitSroaToLVals ctx clsCanon flat dstLVals rhs
    let (hr, r') ← lowerSroaExpr ctx rhs
    if (kind? matches some (.regHandle _)) && !(isSroaVarRoot r' || isSroaAddrRoot r') then
      return hr ++ [.assign (.var dstNm) none r']
    let (hb, srcKey) ←
      if isSroaVarRoot r' then
        pure ([], r')
      else
        let pTmp ← freshTmp "mcp"
        let ptrTy := QualType.plain
          (.ptr { ty := .structTag [clsCanon] false, isConst := true })
        pure ([.decl ptrTy pTmp (.expr (.unary .addrOf r'))], .unary .deref (.var pTmp))
    let clsTy := QualType.plain (.structTag [clsCanon] false)
    let copies ← MonadExcept.ofExcept (copyMemOnlyFields ctx.sym (.var dstNm) srcKey clsTy)
    pure (hr ++ hb ++ copies)

  lowerMemOnlyLocalDecl (ctx : SroaCtx) (clsCanon : String) (ty : QualType) (nm : String)
      (init : CppInitVal) : SroaM (List CppStmt × SroaCtx) := do
    let next := ctx.pushLocal nm (.memLocal clsCanon ty)
    match init with
    | .zeroInit =>
      pure ([.decl ty nm .zeroInit], next)
    | .ctorArgs [.call [ctorMangled] _ args] =>
      requestHelper (.ctorMem clsCanon ctorMangled)
      let ctorExp := (findCtorByMangled ctx.sym ctorMangled).map fun (_, ci) =>
        ci.params.map (·.ty)
      let (h, args') ← lowerSroaExpr.lowerSroaExprList ctx args ctorExp
      let selfPtr := CppExpr.unary .addrOf (.var nm)
      pure (h ++ [.decl ty nm .zeroInit,
        .callStmt [] [s!"{ctorMangled}__mem"] true (selfPtr :: args')], next)
    | .expr srcE =>
      let copies ← lowerMemOnlyCopyStmts ctx nm clsCanon srcE
      pure (.decl ty nm .zeroInit :: copies, next)
    | .ctorArgs _ =>
      throw s!"malformed constructor args for stack-allocated local '{nm}'"

  lowerMemOnlyAssign (ctx : SroaCtx) (nm clsCanon : String) (rhs : CppExpr) :
      SroaM (List CppStmt × SroaCtx) := do
    if rhs == .var nm then
      return ([], ctx)
    let copies ← lowerMemOnlyCopyStmts ctx nm clsCanon rhs
    pure (copies, ctx)

/-! ## Helper Synthesis (Constructors, Destructors & Value/SROA Methods) -/

private def flattenSroaParamList (sym : SymbolTable) (params : List ParamDecl) : List ParamDecl :=
  params.flatMap fun p =>
    match sroaFieldsOfValueQual? sym p.ty with
    | some (_, flat) =>
      flat.map fun (sf, t) =>
        { ty := t, name := p.name.map fun nm => s!"{nm}__f_{sf}" }
    | none => [p]

private def flattenSroaRetQual (sym : SymbolTable) (retTy : QualType) : QualType :=
  match sroaFieldsOfValueQual? sym retTy with
  | some (_, flat) =>
    match flat with
    | [(_, t0)] => t0
    | _ => QualType.plain (.tuple (flat.map (·.2)))
  | none => retTy

private def flattenRetElemTys (sym : SymbolTable) (retTy : QualType) : List QualType :=
  if retTy.ty == .void then []
  else match sroaFieldsOfValueQual? sym retTy with
    | some (_, flat) => flat.map (·.2)
    | none => [retTy]

private def initLocalsFromParams (sym : SymbolTable) (fnName? : Option String)
    (params : List ParamDecl) (paramIdxOff : Nat := 0) : List (String × LocalRep) :=
  ((List.range params.length).zip params).foldr (fun (idx, p) acc =>
    match p.name with
    | some nm =>
      match sroaFieldsOfValueQual? sym p.ty with
      | some (cls, flat) => (nm, .sroaLocal cls flat) :: acc
      | none =>
        let isMem := match p.ty.ty with
          | .ref inner =>
            match fnName? with
            | some fnName => fnParamRefAbiAt sym fnName (idx + paramIdxOff) inner == .memPtr
            | none => refAbiOf sym inner.isConst false inner.ty == .memPtr
          | _ => false
        (nm, .scalar p.ty isMem) :: acc
    | none => acc) []

/-- Build member initializer statements in strict **member declaration order** for a constructor
targeting `memThis`, `regThis`, or `sroaThis`. -/
private def buildMemberInitStmts (ctx : SroaCtx) (cd : ClassDecl) (ci : ClassInfo)
    (inits : List MemberInit) (mode : ThisRep) : SroaM (List CppStmt) := do
  let mut out : List CppStmt := []
  for fi in ci.fields do
    if fi.name == "__vtag" then
      let tagVal := Int.ofNat (ci.vtag.getD 0)
      match mode with
      | .memThis _ =>
        out := out ++ [.assign (.arrow (.var "c0_this") "__vtag") none (.intLit tagVal .u true)]
      | _ => pure ()
      continue
    let mi? := inits.find? (·.fieldName == fi.name)
    let defE? := (cd.fieldDefaults.find? (·.1 == fi.name)).map (·.2)
    let subCls? := nonUnionClassOfQualType? ctx.sym fi.ty
    match subCls? with
    | some subCls =>
      let some subCi := ctx.sym.classes.get? subCls
        | throw s!"unknown member class '{subCls}'"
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
      if let some (subCtorMangled, cargs) := ctorCall? then
        let ctorExp := (findCtorByMangled ctx.sym subCtorMangled).map fun (_, ci) =>
          ci.params.map (·.ty)
        let (hA, cargs') ← lowerSroaExpr.lowerSroaExprList ctx cargs ctorExp
        out := out ++ hA
        match mode with
        | .memThis _ =>
          requestHelper (.ctorMem subCls subCtorMangled)
          out := out ++ [.callStmt [] [s!"{subCtorMangled}__mem"] true
            (.unary .addrOf (.arrow (.var "c0_this") fi.name) :: cargs')]
        | .regThis _ =>
          requestHelper (.ctorVal subCls subCtorMangled)
          out := out ++ [.assign (.dot (.var "c0_this") fi.name) none
            (.call [s!"{subCtorMangled}__val"] true cargs')]
        | .sroaThis _ _ =>
          match subCi.kind with
          | .regHandle _ =>
            requestHelper (.ctorVal subCls subCtorMangled)
            out := out ++ [.assign (.var s!"c0_this__f_{fi.name}") none
              (.call [s!"{subCtorMangled}__val"] true cargs')]
          | .sroa subFlat =>
            requestHelper (.ctorSroa subCls subCtorMangled)
            let fn := s!"{subCtorMangled}__sroa"
            match subFlat with
            | [(sf0, _)] =>
              out := out ++ [.assign (.var s!"c0_this__f_{fi.name}__f_{sf0}") none
                (.call [fn] true cargs')]
            | _ =>
              let tgts := subFlat.map fun (sf, _) =>
                CppCallTarget.lval (.var s!"c0_this__f_{fi.name}__f_{sf}")
              out := out ++ [.callStmt tgts [fn] true cargs']
          | .memOnly =>
            throw s!"non-SROA member '{fi.name}' of class '{subCls}' inside SROA constructor"
        | .none => pure ()
      else if let some mi := mi? then
        if let [copyArg] := mi.args then
          match mode, subCi.kind with
          | .memThis _, .sroa subFlat =>
            let dstLVals := subFlat.map fun (sf, _) =>
              lvalFromSroaKey (.arrow (.var "c0_this") fi.name) sf
            out := out ++ (← emitSroaToLVals ctx subCls subFlat dstLVals copyArg)
          | .sroaThis _ _, .sroa subFlat =>
            let dstLVals := subFlat.map fun (sf, _) =>
              CppLVal.var s!"c0_this__f_{fi.name}__f_{sf}"
            out := out ++ (← emitSroaToLVals ctx subCls subFlat dstLVals copyArg)
          | _, _ =>
            let (hA, copyArg') ← lowerSroaExpr ctx copyArg
            out := out ++ hA
            match mode with
            | .memThis _ =>
              out := out ++ [.assign (.arrow (.var "c0_this") fi.name) none copyArg']
            | .regThis _ =>
              out := out ++ [.assign (.dot (.var "c0_this") fi.name) none copyArg']
            | .sroaThis _ _ =>
              match subCi.kind with
              | .regHandle _ =>
                out := out ++ [.assign (.var s!"c0_this__f_{fi.name}") none copyArg']
              | .sroa _ => pure ()
              | .memOnly =>
                throw s!"non-SROA member '{fi.name}' of class '{subCls}' inside SROA constructor"
            | .none => pure ()
      -- ISO C++ [class.cdtor]/4: immediately after base subobject construction finishes,
      -- overwrite `__vtag` with this concrete derived class's `VTAG`!
      if fi.name == "__base" && ci.isPolymorphic then
        if let (some vt, some root) := (ci.vtag, ci.polyRoot) then
          if mode matches .memThis _ then
            let depth := (baseChainDepth ctx.sym ci.canonName root).getD 1
            let vtagLv := projectPtrVtagLVal (.var "c0_this") depth
            out := out ++ [.assign vtagLv none (.intLit (Int.ofNat vt) .u true)]
    | none =>
      let initExpr? : Option CppExpr := match mi? with
        | some mi => mi.args.head?
        | none => defE?
      if let some ie := initExpr? then
        let (hE, ie') ← lowerSroaExpr ctx ie
        out := out ++ hE
        match mode with
        | .memThis _ =>
          out := out ++ [.assign (.arrow (.var "c0_this") fi.name) none ie']
        | .regThis _ =>
          out := out ++ [.assign (.dot (.var "c0_this") fi.name) none ie']
        | .sroaThis _ _ =>
          out := out ++ [.assign (.var s!"c0_this__f_{fi.name}") none ie']
        | .none => pure ()
      else
        match mode with
        | .memThis _ =>
          if fi.bitWidth.isNone && !(fi.ty.ty matches .array _ _) then
            out := out ++ [.assign (.arrow (.var "c0_this") fi.name) none
              (zeroExprForQualType ctx.sym fi.ty)]
        | _ => pure ()
  pure out

/-- Find the `CtorDecl` corresponding to `ctorMangled` (or synthesize implicit default ctor). -/
private def lookupCtorDecl (cd : ClassDecl) (ci : ClassInfo) (ctorMangled : String) :
    Except String CtorDecl :=
  match (ci.ctors.zip cd.ctors).find? (fun (info, _) => info.mangledName == ctorMangled) with
  | some (_, decl) => pure decl
  | none =>
    if ci.ctors.isEmpty && ctorMangled == s!"{ci.canonName}__ctor" then
      pure { className := ci.canonName, params := [], inits := [], body := some [] }
    else
      throw s!"constructor '{ctorMangled}' not found in class '{ci.canonName}'"

/-- Find the `MethodDecl` corresponding to `methMangled` inside `cd`. -/
private def lookupMethodDecl (cd : ClassDecl) (ci : ClassInfo) (methMangled : String) :
    Except String (MethodInfo × MethodDecl) := do
  let mut idxMap : Std.HashMap String (List MethodInfo) := ci.methods
  let _ := idxMap
  let allInfos : List MethodInfo := ci.methods.toList.foldl (fun acc (_, xs) => acc ++ xs) []
  let some mi := allInfos.find? (·.mangledName == methMangled)
    | throw s!"method '{methMangled}' not found in ClassInfo '{ci.canonName}'"
  let sameParamTys (ps1 ps2 : List ParamDecl) : Bool :=
    ps1.length == ps2.length && (ps1.zip ps2).all fun (a, b) => a.ty == b.ty
  let some md := cd.methods.find? fun m =>
      m.name == mi.methodName && m.isConst == mi.isConst &&
      m.isStatic == mi.isStatic && sameParamTys m.params mi.params
    | throw s!"method declaration '{methMangled}' not found in ClassDecl '{ci.canonName}'"
  pure (mi, md)

/-- Ensure a void `static inline` function ends with a single tail `return;` (when no internal
returns exist) so `C0.Lower.inlineFunction` takes its zero-group fast path. -/
private def ensureFastInlineVoidRet (stmts : List CppStmt) : List CppStmt :=
  match stmts.getLast? with
  | some (.retStmt _) => stmts
  | _ => if cppBlockMayFallThrough stmts then stmts ++ [.retStmt []] else stmts

private def helperInlineFlags (attr : CppInlineAttr) : Bool × CppInlineAttr :=
  let isForbidInl := attr == .noinline || attr == .cold
  (!isForbidInl, attr)

/-- Synthesize one requested `static inline` helper function (`HelperKind`). -/
private def synthesizeHelper (sym : SymbolTable) (classDecls : Std.HashMap String ClassDecl)
    (hk : HelperKind) : SroaM FnDecl := do
  let getCls (c : String) : SroaM (ClassInfo × ClassDecl) := do
    let some ci := sym.classes.get? c | throw s!"unknown class '{c}'"
    let some cd := classDecls.get? c | throw s!"missing ClassDecl for '{c}'"
    pure (ci, cd)
  match hk with
  | .ctorVal clsCanon ctorMangled =>
    let (ci, cd) ← getCls clsCanon
    let cdecl ← MonadExcept.ofExcept (lookupCtorDecl cd ci ctorMangled)
    let clsTy := QualType.plain (.structTag [clsCanon] false)
    let flatParams := flattenSroaParamList sym cdecl.params
    let ctx : SroaCtx := {
      sym, thisRep := .regThis clsCanon
      locals := ("c0_this", .scalar clsTy false) ::
        initLocalsFromParams sym (some hk.fnName) cdecl.params 0
      retTy := some (QualType.plain .void)
      retRewrite := some [.var "c0_this"]
      forceMemLocals := collectAddrTakenInStmts sym (cdecl.body.getD []) false
    }
    let initStmts ← buildMemberInitStmts ctx cd ci cdecl.inits (.regThis clsCanon)
    let (bodyStmts, _) ← lowerSroaStmtList ctx (cdecl.body.getD [])
    let allBody := .decl clsTy "c0_this" .zeroInit :: (initStmts ++ bodyStmts)
    let finalBody :=
      if cppBlockMayFallThrough allBody then allBody ++ [.retStmt [.var "c0_this"]] else allBody
    let (isInl, inlineAttr) := helperInlineFlags cdecl.inlineAttr
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy := clsTy, params := flatParams, body := some finalBody
    }
  | .ctorSroa clsCanon ctorMangled =>
    let (ci, cd) ← getCls clsCanon
    let .sroa flat := ci.kind | throw s!"class '{clsCanon}' is not SROA"
    let cdecl ← MonadExcept.ofExcept (lookupCtorDecl cd ci ctorMangled)
    let flatParams := flattenSroaParamList sym cdecl.params
    let thisVars := flat.map fun (sf, _) => CppExpr.var s!"c0_this__f_{sf}"
    let thisLocals := flat.map fun (sf, t) => (s!"c0_this__f_{sf}", LocalRep.scalar t false)
    let ctx : SroaCtx := {
      sym, thisRep := .sroaThis clsCanon flat
      locals := thisLocals ++ initLocalsFromParams sym (some hk.fnName) cdecl.params 0
      retTy := some (QualType.plain .void)
      retRewrite := some thisVars
      forceMemLocals := collectAddrTakenInStmts sym (cdecl.body.getD []) false
    }
    let zeroDecls := flat.map fun (sf, t) =>
      CppStmt.decl t s!"c0_this__f_{sf}" .zeroInit
    let initStmts ← buildMemberInitStmts ctx cd ci cdecl.inits (.sroaThis clsCanon flat)
    let (bodyStmts, _) ← lowerSroaStmtList ctx (cdecl.body.getD [])
    let allBody := zeroDecls ++ initStmts ++ bodyStmts
    let finalBody :=
      if cppBlockMayFallThrough allBody then allBody ++ [.retStmt thisVars] else allBody
    let retTy := match flat with
      | [(_, t0)] => t0
      | _ => QualType.plain (.tuple (flat.map (·.2)))
    let (isInl, inlineAttr) := helperInlineFlags cdecl.inlineAttr
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy, params := flatParams, body := some finalBody
    }
  | .ctorMem clsCanon ctorMangled =>
    let (ci, cd) ← getCls clsCanon
    let cdecl ← MonadExcept.ofExcept (lookupCtorDecl cd ci ctorMangled)
    let flatParams := flattenSroaParamList sym cdecl.params
    let thisTy := QualType.plain (.ptr (QualType.plain (.structTag [clsCanon] false)))
    let thisParam : ParamDecl := { ty := thisTy, name := some "c0_this" }
    let ctx : SroaCtx := {
      sym, thisRep := .memThis clsCanon
      locals := ("c0_this", .scalar thisTy false) ::
        initLocalsFromParams sym (some hk.fnName) cdecl.params 1
      retTy := some (QualType.plain .void)
      forceMemLocals := collectAddrTakenInStmts sym (cdecl.body.getD []) false
    }
    let initStmts ← buildMemberInitStmts ctx cd ci cdecl.inits (.memThis clsCanon)
    let (bodyStmts, _) ← lowerSroaStmtList ctx (cdecl.body.getD [])
    let finalBody := ensureFastInlineVoidRet (initStmts ++ bodyStmts)
    let (isInl, inlineAttr) := helperInlineFlags cdecl.inlineAttr
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy := QualType.plain .void, params := thisParam :: flatParams, body := some finalBody
    }
  | .dtorVal clsCanon =>
    let (_, cd) ← getCls clsCanon
    let clsTy := QualType.plain (.structTag [clsCanon] false)
    let thisParam : ParamDecl := { ty := clsTy, name := some "c0_this" }
    let dBody := (cd.dtor.bind (·.body)).getD []
    let ctx : SroaCtx := {
      sym, thisRep := .regThis clsCanon
      locals := [("c0_this", .scalar clsTy false)]
      retTy := some (QualType.plain .void)
      forceMemLocals := collectAddrTakenInStmts sym dBody false
    }
    let (bodyStmts, _) ← lowerSroaStmtList ctx dBody
    let (isInl, inlineAttr) := helperInlineFlags ((cd.dtor.map (·.inlineAttr)).getD .auto)
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy := QualType.plain .void, params := [thisParam]
      body := some (ensureFastInlineVoidRet bodyStmts)
    }
  | .dtorSroa clsCanon =>
    let (ci, cd) ← getCls clsCanon
    let .sroa flat := ci.kind | throw s!"class '{clsCanon}' is not SROA"
    let thisParams := flat.map fun (sf, t) =>
      { ty := t, name := some s!"c0_this__f_{sf}" : ParamDecl }
    let thisLocals := flat.map fun (sf, t) => (s!"c0_this__f_{sf}", LocalRep.scalar t false)
    let dBody := (cd.dtor.bind (·.body)).getD []
    let ctx : SroaCtx := {
      sym, thisRep := .sroaThis clsCanon flat, locals := thisLocals
      retTy := some (QualType.plain .void)
      forceMemLocals := collectAddrTakenInStmts sym dBody false
    }
    let (bodyStmts, _) ← lowerSroaStmtList ctx dBody
    let (isInl, inlineAttr) := helperInlineFlags ((cd.dtor.map (·.inlineAttr)).getD .auto)
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy := QualType.plain .void, params := thisParams
      body := some (ensureFastInlineVoidRet bodyStmts)
    }
  | .dtorMem clsCanon =>
    let (_, cd) ← getCls clsCanon
    let thisTy := QualType.plain (.ptr (QualType.plain (.structTag [clsCanon] false)))
    let thisParam : ParamDecl := { ty := thisTy, name := some "c0_this" }
    let dBody := (cd.dtor.bind (·.body)).getD []
    let ctx : SroaCtx := {
      sym, thisRep := .memThis clsCanon, locals := [("c0_this", .scalar thisTy false)]
      retTy := some (QualType.plain .void)
      forceMemLocals := collectAddrTakenInStmts sym dBody false
    }
    let (bodyStmts, _) ← lowerSroaStmtList ctx dBody
    let (isInl, inlineAttr) := helperInlineFlags ((cd.dtor.map (·.inlineAttr)).getD .auto)
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy := QualType.plain .void, params := [thisParam]
      body := some (ensureFastInlineVoidRet bodyStmts)
    }
  | .methodVal clsCanon methMangled =>
    let (ci, cd) ← getCls clsCanon
    let (mi, md) ← MonadExcept.ofExcept (lookupMethodDecl cd ci methMangled)
    let clsTy := QualType.plain (.structTag [clsCanon] false)
    let thisParam : ParamDecl := { ty := clsTy, name := some "c0_this" }
    let flatParams := flattenSroaParamList sym md.params
    let retElems := flattenRetElemTys sym mi.retTy
    let ctx : SroaCtx := {
      sym, thisRep := .regThis clsCanon
      locals := ("c0_this", .scalar clsTy false) ::
        initLocalsFromParams sym (some mi.mangledName) md.params 1
      retTy := some mi.retTy
      retRewrite := some [.var "c0_this"]
      forceMemLocals := collectAddrTakenInStmts sym (md.body.getD []) false
    }
    let (bodyStmts, _) ← lowerSroaStmtList ctx (md.body.getD [])
    let finalBody :=
      if mi.retTy.ty == .void && cppBlockMayFallThrough bodyStmts then
        bodyStmts ++ [.retStmt [.var "c0_this"]]
      else bodyStmts
    let retTy :=
      if retElems.isEmpty then clsTy else QualType.plain (.tuple (clsTy :: retElems))
    let (isInl, inlineAttr) := helperInlineFlags md.inlineAttr
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy, params := thisParam :: flatParams, body := some finalBody
    }
  | .methodCVal clsCanon methMangled =>
    let (ci, cd) ← getCls clsCanon
    let (mi, md) ← MonadExcept.ofExcept (lookupMethodDecl cd ci methMangled)
    let clsTy : QualType := { ty := .structTag [clsCanon] false, isConst := true }
    let thisParam : ParamDecl := { ty := clsTy, name := some "c0_this" }
    let flatParams := flattenSroaParamList sym md.params
    let flatRet := flattenSroaRetQual sym mi.retTy
    let ctx : SroaCtx := {
      sym, thisRep := .regThis clsCanon
      locals := ("c0_this", .scalar clsTy false) ::
        initLocalsFromParams sym (some mi.mangledName) md.params 1
      retTy := some mi.retTy
      forceMemLocals := collectAddrTakenInStmts sym (md.body.getD []) false
    }
    let (bodyStmts, _) ← lowerSroaStmtList ctx (md.body.getD [])
    let finalBody := if flatRet.ty == .void then ensureFastInlineVoidRet bodyStmts else bodyStmts
    let (isInl, inlineAttr) := helperInlineFlags md.inlineAttr
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy := flatRet, params := thisParam :: flatParams, body := some finalBody
    }
  | .methodSroa clsCanon methMangled =>
    let (ci, cd) ← getCls clsCanon
    let .sroa flat := ci.kind | throw s!"class '{clsCanon}' is not SROA"
    let (mi, md) ← MonadExcept.ofExcept (lookupMethodDecl cd ci methMangled)
    let thisParams := flat.map fun (sf, t) =>
      { ty := { t with isConst := mi.isConst || t.isConst }
        name := some s!"c0_this__f_{sf}" : ParamDecl }
    let flatParams := flattenSroaParamList sym md.params
    let retElems := flattenRetElemTys sym mi.retTy
    let thisVars := flat.map fun (sf, _) => CppExpr.var s!"c0_this__f_{sf}"
    let thisLocals := flat.map fun (sf, t) => (s!"c0_this__f_{sf}", LocalRep.scalar t false)
    let ctx : SroaCtx := {
      sym, thisRep := .sroaThis clsCanon flat
      locals := thisLocals ++ initLocalsFromParams sym (some mi.mangledName) md.params 1
      retTy := some mi.retTy
      retRewrite := if mi.isConst then none else some thisVars
      forceMemLocals := collectAddrTakenInStmts sym (md.body.getD []) false
    }
    let (bodyStmts, _) ← lowerSroaStmtList ctx (md.body.getD [])
    let finalBody :=
      if mi.isConst then
        if mi.retTy.ty == .void then ensureFastInlineVoidRet bodyStmts else bodyStmts
      else if mi.retTy.ty == .void && cppBlockMayFallThrough bodyStmts then
        bodyStmts ++ [.retStmt thisVars]
      else bodyStmts
    let retTy :=
      if mi.isConst then flattenSroaRetQual sym mi.retTy
      else
        match (flat.map (·.2)) ++ retElems with
        | [t0] => t0
        | ts => QualType.plain (.tuple ts)
    let (isInl, inlineAttr) := helperInlineFlags md.inlineAttr
    pure {
      name := hk.fnName, isStatic := true, isInline := isInl, inlineAttr
      retTy, params := thisParams ++ flatParams, body := some finalBody
    }

/-- Lower a regular class method `md` to its top-level `FnDecl`. -/
private def lowerRegularMethod (sym : SymbolTable) (ci : ClassInfo) (mi : MethodInfo)
    (md : MethodDecl) : SroaM FnDecl := do
  let isForbidInl := md.inlineAttr == .noinline || md.inlineAttr == .cold
  let isInl := md.isInline && !isForbidInl
  let flatParams := flattenSroaParamList sym md.params
  let flatRet := flattenSroaRetQual sym mi.retTy
  if mi.isStatic then
    let body'? ← md.body.mapM fun b => do
      let ctx : SroaCtx := {
        sym, thisRep := .none, locals := initLocalsFromParams sym (some mi.mangledName) md.params 0
        retTy := some mi.retTy
        forceMemLocals := collectAddrTakenInStmts sym b false
      }
      let (bs, _) ← lowerSroaStmtList ctx b
      pure (if isInl && flatRet.ty == .void then ensureFastInlineVoidRet bs else bs)
    pure {
      name := mi.mangledName, isStatic := isInl, isInline := isInl, inlineAttr := md.inlineAttr
      retTy := flatRet, params := flatParams, body := body'?, pragmas := md.pragmas
    }
  else if (ci.kind matches .regHandle _) && mi.isConst && !methodUsesMemThis sym ci mi then
    let thisTy : QualType := { ty := .structTag [ci.canonName] false, isConst := true }
    let thisParam : ParamDecl := { ty := thisTy, name := some "c0_this" }
    let body'? ← md.body.mapM fun b => do
      let ctx : SroaCtx := {
        sym, thisRep := .regThis ci.canonName
        locals := ("c0_this", .scalar thisTy false) ::
          initLocalsFromParams sym (some mi.mangledName) md.params 1
        retTy := some mi.retTy
        forceMemLocals := collectAddrTakenInStmts sym b false
      }
      let (bs, _) ← lowerSroaStmtList ctx b
      pure (if isInl && flatRet.ty == .void then ensureFastInlineVoidRet bs else bs)
    pure {
      name := mi.mangledName, isStatic := isInl, isInline := isInl, inlineAttr := md.inlineAttr
      retTy := flatRet, params := thisParam :: flatParams, body := body'?, pragmas := md.pragmas
    }
  else
    let innerTy : QualType := { ty := .structTag [ci.canonName] false, isConst := mi.isConst }
    let thisTy := QualType.plain (.ptr innerTy)
    let thisParam : ParamDecl := { ty := thisTy, name := some "c0_this" }
    let body'? ← md.body.mapM fun b => do
      let ctx : SroaCtx := {
        sym, thisRep := .memThis ci.canonName
        locals := ("c0_this", .scalar thisTy false) ::
          initLocalsFromParams sym (some mi.mangledName) md.params 1
        retTy := some mi.retTy
        forceMemLocals := collectAddrTakenInStmts sym b false
      }
      let (bs, _) ← lowerSroaStmtList ctx b
      pure (if isInl && flatRet.ty == .void then ensureFastInlineVoidRet bs else bs)
    pure {
      name := mi.mangledName, isStatic := isInl, isInline := isInl, inlineAttr := md.inlineAttr
      retTy := flatRet, params := thisParam :: flatParams, body := body'?, pragmas := md.pragmas
    }

private partial def collectFnCallsInExpr : CppExpr → List String
  | .cast _ s | .staticCast _ s | .reinterpretCast _ s | .sizeofExpr s
  | .unary _ s | .stdMove s | .field s _ | .arrow s _ => collectFnCallsInExpr s
  | .binary _ a b | .index a b | .spanMake _ a b =>
    collectFnCallsInExpr a ++ collectFnCallsInExpr b
  | .ternary c t f =>
    collectFnCallsInExpr c ++ collectFnCallsInExpr t ++ collectFnCallsInExpr f
  | .call [fn] _ as => fn :: as.flatMap collectFnCallsInExpr
  | .call _ _ as | .ctorCall _ as | .stdCall _ _ as | .tupleLit as =>
    as.flatMap collectFnCallsInExpr
  | .methodCall o _ as | .arrowMethodCall o _ as =>
    collectFnCallsInExpr o ++ as.flatMap collectFnCallsInExpr
  | .optSome _ v | .expErr _ _ v => collectFnCallsInExpr v
  | .expOk _ _ v? => match v? with | some v => collectFnCallsInExpr v | none => []
  | _ => []

private partial def collectFnCallsInStmts (ss : List CppStmt) : List String :=
  ss.flatMap fun s => match s with
    | .block xs => collectFnCallsInStmts xs
    | .decl _ _ (.expr e) | .autoDecl _ _ e | .structBindDecl _ _ _ e => collectFnCallsInExpr e
    | .decl _ _ (.ctorArgs es) | .ctorDecl _ _ es | .retStmt es =>
      es.flatMap collectFnCallsInExpr
    | .assign _ _ e | .exprStmt e | .assumeStmt e | .checkStmt e _ | .assertStmt e _
    | .staticAssertStmt e _ => collectFnCallsInExpr e
    | .callStmt _ [fn] _ as => fn :: as.flatMap collectFnCallsInExpr
    | .callStmt _ _ _ as => as.flatMap collectFnCallsInExpr
    | .ifStmt c t e? =>
      collectFnCallsInExpr c ++ collectFnCallsInStmts [t] ++
      (match e? with | some e => collectFnCallsInStmts [e] | none => [])
    | .whileStmt c b | .doWhileStmt b c =>
      collectFnCallsInExpr c ++ collectFnCallsInStmts [b]
    | .forStmt i? c? st? b =>
      (match i? with | some i => collectFnCallsInStmts [i] | none => []) ++
      (match c? with | some c => collectFnCallsInExpr c | none => []) ++
      (match st? with | some st => collectFnCallsInStmts [st] | none => []) ++
      collectFnCallsInStmts [b]
    | .switchStmt sc arms =>
      collectFnCallsInExpr sc ++ arms.flatMap fun a => collectFnCallsInStmts a.body
    | .labelStmt _ inner => collectFnCallsInStmts [inner]
    | _ => []

/-- Emit synthesized helpers in strict dependency post-order (callees before callers). -/
private def topoOrderHelperDecls (helpers : List FnDecl) : List CppDecl := Id.run do
  let mut byName : Std.HashMap String FnDecl := {}
  for fn in helpers do
    byName := byName.insert fn.name fn
  let mut state : Std.HashMap String Nat := {} -- 1 = visiting, 2 = done
  let mut out : List CppDecl := []
  for fn in helpers do
    if state.getD fn.name 0 == 0 then
      let mut stack : List (String × Bool) := [(fn.name, false)]
      while !stack.isEmpty do
        match stack with
        | [] => break
        | (cur, true) :: rest =>
          stack := rest
          if state.getD cur 0 != 2 then
            state := state.insert cur 2
            if let some f := byName.get? cur then
              out := out ++ [.fnDecl f]
        | (cur, false) :: rest =>
          stack := rest
          let st := state.getD cur 0
          if st == 0 then
            state := state.insert cur 1
            if let some f := byName.get? cur then
              let callees := collectFnCallsInStmts (f.body.getD [])
              let deps := callees.filter (fun c => byName.contains c && state.getD c 0 == 0)
              stack := (deps.map (·, false)) ++ [(cur, true)] ++ rest
  return out

/-- Pass 5 entry point returning both lowered `CppUnit` and `SymbolTable` updated with flattened
`.sroa` parameter/return signatures. -/
def lowerClassesAndSroaWithSym (sym : SymbolTable) (unit : CppUnit) :
    Except String (CppUnit × SymbolTable) := do
  let mut classDecls : Std.HashMap String ClassDecl := {}
  let mut fnInlineAttrs : Std.HashMap String CppInlineAttr := {}
  let mut fnIsInlines : Std.HashMap String Bool := {}
  for d in unit.decls do
    match d with
    | .classDecl cd =>
      if !cd.isForwardDecl then
        classDecls := classDecls.insert cd.name cd
    | .fnDecl fd =>
      if fd.qualClass.isNone then
        let prevAttr := fnInlineAttrs.getD fd.name .auto
        let merged ←
          if prevAttr == .auto then pure fd.inlineAttr
          else if fd.inlineAttr == .auto then pure prevAttr
          else if prevAttr == fd.inlineAttr then pure prevAttr
          else throw s!"conflicting inline attributes for '{fd.name}'"
        fnInlineAttrs := fnInlineAttrs.insert fd.name merged
        fnIsInlines := fnIsInlines.insert fd.name
          (fnIsInlines.getD fd.name false || fd.isInline)
    | _ => pure ()
  let runLower : SroaM (List CppDecl) := do
    let mut structDecls : List CppDecl := []
    let mut bodyDecls : List CppDecl := []
    for d in unit.decls do
      match d with
      | .classDecl cd =>
        if cd.isForwardDecl then continue
        structDecls := structDecls ++ [.classDecl {
          cd with
          isFinal := false, bases := []
          ctors := [], dtor := none, methods := [], operators := [], consts := []
        }]
        if let some ci := sym.classes.get? cd.name then
          if ci.hasVirtualDtor && !ci.isAbstract then
            requestHelper (.dtorMem ci.canonName)
          let allInfos : List MethodInfo :=
            ci.methods.toList.foldl (fun acc (_, xs) => acc ++ xs) []
          for md in cd.methods do
            let sameParamTys (ps1 ps2 : List ParamDecl) : Bool :=
              ps1.length == ps2.length && (ps1.zip ps2).all fun (a, b) => a.ty == b.ty
            if let some mi := allInfos.find? fun m =>
                m.methodName == md.name && m.isConst == md.isConst &&
                m.isStatic == md.isStatic && sameParamTys m.params md.params then
              if md.body.isSome then
                let loweredFn ← lowerRegularMethod sym ci mi md
                bodyDecls := bodyDecls ++ [.fnDecl loweredFn]
      | .fnDecl fd =>
        if fd.qualClass.isSome then
          throw s!"unmerged out-of-line method '{fd.name}' reached lowerClassesAndSroa"
        let flatPs := flattenSroaParamList sym fd.params
        let flatRet := flattenSroaRetQual sym fd.retTy
        let mergedAttr := fnInlineAttrs.getD fd.name fd.inlineAttr
        let mergedIsInl :=
          (fnIsInlines.getD fd.name fd.isInline) &&
          mergedAttr != .noinline && mergedAttr != .cold
        match fd.body with
        | none =>
          bodyDecls := bodyDecls ++ [.fnDecl {
            fd with
            retTy := flatRet, params := flatPs
            isInline := mergedIsInl, inlineAttr := mergedAttr
          }]
        | some body =>
          let ctx : SroaCtx := {
            sym, thisRep := .none, locals := initLocalsFromParams sym (some fd.name) fd.params
            retTy := some fd.retTy
            forceMemLocals := collectAddrTakenInStmts sym body false
          }
          let (body', _) ← lowerSroaStmtList ctx body
          bodyDecls := bodyDecls ++ [.fnDecl {
            fd with
            retTy := flatRet, params := flatPs, body := some body'
            isInline := mergedIsInl, inlineAttr := mergedAttr
          }]
      | .outOfLineCtor _ _ | .outOfLineDtor _ _ =>
        throw "unmerged out-of-line ctor/dtor reached lowerClassesAndSroa"
      | .pragma _ | .staticAssert _ _ | .constTable _ =>
        bodyDecls := bodyDecls ++ [d]
      | other =>
        bodyDecls := bodyDecls ++ [other]
    -- Worklist-synthesize all lazily requested `static inline` helpers (and transitive callees!)
    let mut helperFns : List FnDecl := []
    let mut fuel : Nat := 4096
    while fuel > 0 do
      fuel := fuel - 1
      let st ← get
      match st.pendingHelpers with
      | [] => break
      | hk :: rest =>
        set { st with pendingHelpers := rest }
        let fnDecl ← synthesizeHelper sym classDecls hk
        helperFns := helperFns ++ [fnDecl]
    if !(← get).pendingHelpers.isEmpty then
      throw "helper synthesis exceeded 4096-step worklist budget"
    let sortedHelpers := topoOrderHelperDecls helperFns
    pure (structDecls ++ sortedHelpers ++ bodyDecls)
  let (decls', _) ← runLower.run {}
  let mut byMangled := sym.fnByMangled
  let baseStem (nm : String) : String :=
    if nm.endsWith "__cval" || nm.endsWith "__sroa" then (nm.dropEnd 6).toString
    else if nm.endsWith "__val" || nm.endsWith "__mem" then (nm.dropEnd 5).toString
    else nm
  for d in decls' do
    if let .fnDecl fd := d then
      let inhDirty := (byMangled.get? (baseStem fd.name)).any (·.hasMutableReinterpret)
      if let some prev := byMangled.get? fd.name then
        byMangled := byMangled.insert fd.name {
          prev with
          retTy := fd.retTy, params := fd.params
          hasMutableReinterpret := prev.hasMutableReinterpret || inhDirty
        }
      else
        byMangled := byMangled.insert fd.name {
          mangledName := fd.name, stem := fd.name, rawName := fd.name
          retTy := fd.retTy, params := fd.params, isExternC := fd.isExternC
          isStatic := fd.isStatic, isInline := fd.isInline, hasDef := fd.body.isSome
          hasMutableReinterpret := inhDirty
        }
  pure ({ decls := decls' }, { sym with fnByMangled := byMangled })

/-- Pass 5 entry point: lower all classes, methods, constructors, destructors, `.regHandle`
values, and `.sroa` locals into a pure C0-ready `CppUnit` (with lazy `static inline` helpers). -/
def lowerClassesAndSroa (sym : SymbolTable) (unit : CppUnit) : Except String CppUnit := do
  let (u, _) ← lowerClassesAndSroaWithSym sym unit
  pure u

end LeanQbe.T.Frontend.C0.Cpp
