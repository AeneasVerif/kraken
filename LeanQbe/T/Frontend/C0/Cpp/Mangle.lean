/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.ConstEval
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
# C++0 Namespace Resolution, Symbol Table & Deterministic Mangling (`Mangle`)

Pass 1 of the C++0 pipeline, shared across PR-CPP-1, PR-CPP-2 (`ClassRaii`),
PR-CPP-3 (`OverloadStd`), and PR-CPP-4 (`Lower`):

* Flattens `namespace a::b` and reopened namespaces with deterministic `ns__name` mangling
  (never leading `_`, so `PrintC.baseMangle` preserves symbols verbatim).
* Enforces `extern "C"` unmangled linkage (forbidding `T&`, `auto`, builtin templates, and
  overloading in `extern "C"` signatures).
* Resolves `using namespace`, `using ns::sym`, `using Alias = T`, `typedef`, `enum class`,
  and `constexpr` constants (with ambiguity detection across `using namespace` sets).
* Computes preliminary SysV LP64 layouts via `C0.Layout.layoutAggregate` so `ConstRef`
  immediately distinguishes `≤ 8B` register handles from `> 8B` memory-backed structs.
* Exposes `SymbolTable`, prefix-free `mangleType`, `mangleFnName`, and scope lookup helpers.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Deterministic Mangling Helpers -/

/-- Order-preserving O(N) list deduplication backed by `Std.HashSet`. -/
public def dedupHashable {α : Type} [BEq α] [Hashable α] (xs : List α) : List α := Id.run do
  let mut seen : Std.HashSet α := {}
  let mut out : Array α := #[]
  for x in xs do
    if !seen.contains x then
      seen := seen.insert x
      out := out.push x
  return out.toList

public abbrev dedupStrList (xs : List String) : List String := dedupHashable xs

private def mangleInjAtom (s : String) : String :=
  s!"{s.length}_{s}"

private partial def mangleTypeAux (inj : Bool) (qt : QualType) : String :=
  match qt.ty with
  | .void => "v"
  | .bool => "b"
  | .int false w => s!"u{w}"
  | .int true w => s!"i{w}"
  | .f64 => "f64"
  | .ptr e => if e.isConst then s!"cp_{mangleTypeAux inj e}" else s!"p_{mangleTypeAux inj e}"
  | .ref e => if e.isConst then s!"cr_{mangleTypeAux inj e}" else s!"r_{mangleTypeAux inj e}"
  | .rvalRef e =>
    if e.isConst then s!"crr_{mangleTypeAux inj e}" else s!"rr_{mangleTypeAux inj e}"
  | .array e len? => s!"arr_{len?.getD 0}_{mangleTypeAux inj e}"
  | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ =>
    if inj then
      let ps := p.map mangleInjAtom
      s!"s{p.length}_{String.intercalate "_" ps}"
    else s!"s_{manglePath p}"
  | .anonAggregate _ _ => "anon"
  | .tuple ts =>
    let pfx := if inj then "tup" else "tup_"
    s!"{pfx}{ts.length}_{String.intercalate "_" (ts.map (mangleTypeAux inj))}"
  | .optional e => s!"opt_{mangleTypeAux inj e}"
  | .expected ok err => s!"exp_{mangleTypeAux inj ok}_{mangleTypeAux inj err}"
  | .span e => s!"sp_{mangleTypeAux inj e}"
  | .uniquePtr e => s!"uptr_{mangleTypeAux inj e}"
  | .boringArray e => s!"barr_{mangleTypeAux inj e}"
  | .inplaceVector e cap => s!"ivec_{cap}_{mangleTypeAux inj e}"
  | .fnPtr ret ps =>
    let psTag :=
      if ps.isEmpty then "" else "_" ++ String.intercalate "_" (ps.map (mangleTypeAux inj))
    let pfx := if inj then "fp" else "fp_"
    s!"{pfx}{ps.length}_{mangleTypeAux inj ret}{psTag}"
  | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ => "tmpl"
  | .auto => "auto"
  | .nullptrTy => "np"

/-- Length-prefixed injective type tag used when unprefixed mangling collides. -/
public partial def mangleTypeInj (qt : QualType) : String := mangleTypeAux true qt

/-- Prefix-free injective type tag used when mangling overloaded functions/methods. -/
public partial def mangleType (qt : QualType) : String := mangleTypeAux false qt

/-- Mangled suffix for overloadable operators (used by PR-CPP-3). -/
public def mangleOpName : OverloadOp → String
  | .eq => "op_eq"
  | .ne => "op_ne"
  | .lt => "op_lt"
  | .le => "op_le"
  | .gt => "op_gt"
  | .ge => "op_ge"
  | .add => "op_add"
  | .sub => "op_sub"
  | .mul => "op_mul"
  | .div => "op_div"
  | .mod => "op_mod"
  | .bitand => "op_bitand"
  | .bitor => "op_bitor"
  | .bitxor => "op_bitxor"
  | .shl => "op_shl"
  | .shr => "op_shr"
  | .index => "op_index"
  | .call => "op_call"
  | .unaryNeg => "op_neg"
  | .unaryBitnot => "op_bitnot"
  | .unaryLognot => "op_lognot"
  | .unaryDeref => "op_deref"
  | .arrow => "op_arrow"
  | .convBool => "op_bool"

/-- Compute final emitted C0 function name (`extern "C"` stays unmangled; non-overloaded
functions keep clean `stem`; overloaded sets append prefix-free parameter type tags). -/
public def mangleFnName (stem : String) (paramTys : List QualType)
    (isOverloaded : Bool) (isExternC : Bool) : String :=
  if isExternC || !isOverloaded then stem
  else if paramTys.isEmpty then s!"{stem}__void"
  else s!"{stem}__{String.intercalate "_" (paramTys.map mangleType)}"

/-! ## Shared Symbol Table Structures -/

/-- Storage/ABI classification for classes and structs. -/
public inductive ClassKind : Type
  | regHandle (byteSize : Nat)
  | sroa (scalarFields : List (String × QualType))
  | memOnly

/-- Resolved field metadata on a `ClassInfo`. -/
public structure FieldInfo : Type where
  name : String
  ty : QualType
  bitWidth : Option Nat := none
  access : Access := .public_
  isMutable : Bool := false

/-- Resolved member function metadata (populated by PR-CPP-2 `ClassRaii` & Tier-2 `Obj`). -/
public structure MethodInfo : Type where
  mangledName : String
  className : String
  methodName : String
  retTy : QualType
  params : List ParamDecl
  access : Access := .public_
  isConst : Bool := false
  isStatic : Bool := false
  isInline : Bool := false
  hasBareThis : Bool := false
  isVirtual : Bool := false
  isOverride : Bool := false
  isFinal : Bool := false
  isPureVirtual : Bool := false
  hasBody : Bool := true
  vtableRoot : Option String := none
  vtableName : Option String := none

/-- Resolved constructor metadata (populated by PR-CPP-2 `ClassRaii`). -/
public structure CtorInfo : Type where
  mangledName : String
  className : String
  params : List ParamDecl
  access : Access := .public_
  isExplicit : Bool := false
  isDeleted : Bool := false
  hasBody : Bool := true

/-- Resolved class/struct/union metadata shared across all C++0 passes. -/
public structure ClassInfo : Type where
  canonName : String
  nsPath : List String := []
  rawName : String := ""
  isClass : Bool := false
  isUnion : Bool := false
  isFinal : Bool := false
  baseClass : Option String := none
  ancestors : List String := []
  polyRoot : Option String := none
  isPolymorphic : Bool := false
  isAbstract : Bool := false
  unimplPureMethod : Option String := none
  hasVirtualDtor : Bool := false
  dtorIsFinal : Bool := false
  vdtorTableName : Option String := none
  vtag : Option Nat := none
  vtagLo : Nat := 0
  vtagCount : Nat := 0
  kind : ClassKind := .memOnly
  sizeBytes : Nat := 0
  alignBytes : Nat := 1
  fieldLocs : List (String × FieldLoc) := []
  fields : List FieldInfo := []
  ctors : List CtorInfo := []
  hasUserDtor : Bool := false
  hasSubobjDtor : Bool := false
  hasMoveCtor : Bool := false
  hasMoveAssign : Bool := false
  hasCopyCtor : Bool := false
  hasCopyAssign : Bool := false
  copyCtorMangled : Option String := none
  copyAssignMangled : Option String := none
  isMoveOnly : Bool := false
  hasDeletedCopyAssign : Bool := false
  dtorMangledName : Option String := none
  dtorHasBody : Bool := true
  methods : Std.HashMap String (List MethodInfo) := {}
  operators : List (OverloadOp × MethodInfo) := []
  consts : Std.HashMap String (QualType × Int) := {}
  typeAliases : Std.HashMap String QualType := {}
  isLambdaClosure : Bool := false
  friendOfClass : Option String := none

/-- Resolved `enum` / `enum class` metadata. -/
public structure EnumInfo : Type where
  canonName : String
  isScoped : Bool
  baseTy : QualType
  items : Std.HashMap String Int := {}

/-- Resolved free function metadata. -/
public structure FnInfo : Type where
  mangledName : String
  stem : String
  nsPath : List String := []
  rawName : String := ""
  retTy : QualType
  params : List ParamDecl
  isExternC : Bool := false
  isStatic : Bool := false
  hasThisParam : Bool := false
  isInline : Bool := false
  isConstexpr : Bool := false
  isDeleted : Bool := false
  hasDef : Bool := false

/-- Active `using` directives in a namespace or lexical block. -/
public structure ScopeUsings : Type where
  usingNamespaces : List (List String) := []
  symbolImports : Std.HashMap String (List String) := {}
  localSymbolImports : Std.HashMap String (List String) := {}
  typeAliases : Std.HashMap String QualType := {}

/-- Unified symbol table shared by PR-CPP-1, PR-CPP-2, PR-CPP-3, and PR-CPP-4. -/
public structure SymbolTable : Type where
  classes : Std.HashMap String ClassInfo := {}
  enums : Std.HashMap String EnumInfo := {}
  typedefs : Std.HashMap String QualType := {}
  consts : Std.HashMap String (QualType × Int) := {}
  constTables : Std.HashMap String (QualType × Nat) := {}
  fnOverloads : Std.HashMap String (List FnInfo) := {}
  fnByMangled : Std.HashMap String FnInfo := {}
  freeOperators : List (OverloadOp × FnInfo) := []
  nsTypes : Std.HashMap String (Std.HashMap String QualType) := {}
  nsClasses : Std.HashMap String (Std.HashMap String String) := {}
  nsEnums : Std.HashMap String (Std.HashMap String String) := {}
  nsConsts : Std.HashMap String (Std.HashMap String (QualType × Int)) := {}
  nsFns : Std.HashMap String (Std.HashMap String String) := {}
  nsUsings : Std.HashMap String ScopeUsings := {}
  externCNames : Std.HashSet String := {}
  fnEnclosingNs : Std.HashMap String (List String) := {}
  fnScopeUsings : Std.HashMap String ScopeUsings := {}
  callTables : List CallTableDecl := []
  deferredStaticAsserts : List (List String × ScopeUsings × CppExpr × String) := []
  outOfLineCtors : Std.HashSet String := {}
  outOfLineDtors : Std.HashSet String := {}
  realFnPtr : Bool := true
  contextParam : Option (String × QualType) := none

/-! ## Compact Manual `Inhabited`, `BEq`, and `Repr` Instances (Opaque Bodies) -/

public def ClassKind.defaultVal : ClassKind := .memOnly
public def ClassKind.beqImpl : ClassKind → ClassKind → Bool
  | .regHandle a, .regHandle b => a == b
  | .sroa a, .sroa b => a == b
  | .memOnly, .memOnly => true
  | _, _ => false
public def ClassKind.reprImpl (k : ClassKind) (_ : Nat) : Std.Format :=
  match k with
  | .regHandle n => .text s!"ClassKind.regHandle {n}"
  | .sroa fs => .text s!"ClassKind.sroa {repr fs}"
  | .memOnly => .text "ClassKind.memOnly"
public instance instInhabitedClassKind : Inhabited ClassKind := ⟨ClassKind.defaultVal⟩
public instance instBEqClassKind : BEq ClassKind := ⟨ClassKind.beqImpl⟩
public instance instReprClassKind : Repr ClassKind := ⟨ClassKind.reprImpl⟩

public def FieldInfo.defaultVal : FieldInfo := { name := "", ty := default }
public def FieldInfo.beqImpl (a b : FieldInfo) : Bool :=
  a.name == b.name && a.ty == b.ty && a.bitWidth == b.bitWidth &&
    a.access == b.access && a.isMutable == b.isMutable
public def FieldInfo.reprImpl (f : FieldInfo) (_ : Nat) : Std.Format :=
  .text s!"FieldInfo({repr f.name}, {repr f.ty})"
public instance instInhabitedFieldInfo : Inhabited FieldInfo := ⟨FieldInfo.defaultVal⟩
public instance instBEqFieldInfo : BEq FieldInfo := ⟨FieldInfo.beqImpl⟩
public instance instReprFieldInfo : Repr FieldInfo := ⟨FieldInfo.reprImpl⟩

public def MethodInfo.defaultVal : MethodInfo :=
  { mangledName := "", className := "", methodName := "", retTy := default, params := [],
    hasBody := false }
public def MethodInfo.beqImpl (a b : MethodInfo) : Bool :=
  a.mangledName == b.mangledName && a.className == b.className &&
    a.methodName == b.methodName && a.retTy == b.retTy && a.params == b.params &&
    a.access == b.access && a.isConst == b.isConst && a.isStatic == b.isStatic &&
    a.isInline == b.isInline && a.hasBareThis == b.hasBareThis &&
    a.isVirtual == b.isVirtual && a.isOverride == b.isOverride && a.isFinal == b.isFinal &&
    a.isPureVirtual == b.isPureVirtual && a.hasBody == b.hasBody &&
    a.vtableRoot == b.vtableRoot && a.vtableName == b.vtableName
public def MethodInfo.reprImpl (m : MethodInfo) (_ : Nat) : Std.Format :=
  .text s!"MethodInfo({repr m.mangledName})"
public instance instInhabitedMethodInfo : Inhabited MethodInfo := ⟨MethodInfo.defaultVal⟩
public instance instBEqMethodInfo : BEq MethodInfo := ⟨MethodInfo.beqImpl⟩
public instance instReprMethodInfo : Repr MethodInfo := ⟨MethodInfo.reprImpl⟩

public def CtorInfo.defaultVal : CtorInfo :=
  { mangledName := "", className := "", params := [], hasBody := false }
public def CtorInfo.beqImpl (a b : CtorInfo) : Bool :=
  a.mangledName == b.mangledName && a.className == b.className && a.params == b.params &&
    a.access == b.access && a.isExplicit == b.isExplicit && a.isDeleted == b.isDeleted &&
    a.hasBody == b.hasBody
public def CtorInfo.reprImpl (c : CtorInfo) (_ : Nat) : Std.Format :=
  .text s!"CtorInfo({repr c.mangledName})"
public instance instInhabitedCtorInfo : Inhabited CtorInfo := ⟨CtorInfo.defaultVal⟩
public instance instBEqCtorInfo : BEq CtorInfo := ⟨CtorInfo.beqImpl⟩
public instance instReprCtorInfo : Repr CtorInfo := ⟨CtorInfo.reprImpl⟩

public def ClassInfo.defaultVal : ClassInfo :=
  { canonName := "", alignBytes := 0, dtorHasBody := false }
public instance instInhabitedClassInfo : Inhabited ClassInfo := ⟨ClassInfo.defaultVal⟩

public def EnumInfo.defaultVal : EnumInfo :=
  { canonName := "", isScoped := false, baseTy := default }
public instance instInhabitedEnumInfo : Inhabited EnumInfo := ⟨EnumInfo.defaultVal⟩

public def FnInfo.defaultVal : FnInfo :=
  { mangledName := "", stem := "", retTy := default, params := [] }
public def FnInfo.beqImpl (a b : FnInfo) : Bool :=
  a.mangledName == b.mangledName && a.stem == b.stem && a.nsPath == b.nsPath &&
    a.rawName == b.rawName && a.retTy == b.retTy && a.params == b.params &&
    a.isExternC == b.isExternC && a.isStatic == b.isStatic &&
    a.hasThisParam == b.hasThisParam && a.isInline == b.isInline &&
    a.isConstexpr == b.isConstexpr && a.isDeleted == b.isDeleted && a.hasDef == b.hasDef
public def FnInfo.reprImpl (f : FnInfo) (_ : Nat) : Std.Format :=
  .text s!"FnInfo({repr f.mangledName})"
public instance instInhabitedFnInfo : Inhabited FnInfo := ⟨FnInfo.defaultVal⟩
public instance instBEqFnInfo : BEq FnInfo := ⟨FnInfo.beqImpl⟩
public instance instReprFnInfo : Repr FnInfo := ⟨FnInfo.reprImpl⟩

public def ScopeUsings.defaultVal : ScopeUsings := {}
public instance instInhabitedScopeUsings : Inhabited ScopeUsings := ⟨ScopeUsings.defaultVal⟩

public def SymbolTable.defaultVal : SymbolTable := { realFnPtr := false }
public instance instInhabitedSymbolTable : Inhabited SymbolTable := ⟨SymbolTable.defaultVal⟩

/-! ## Inheritance, Member Access & Shared Type Compatibility Helpers -/

/-- Whether `subCanon` is `baseCanon` or a transitive derived subclass of `baseCanon`. -/
public def isDerivedFrom (sym : SymbolTable) (subCanon baseCanon : String) : Bool :=
  subCanon == baseCanon ||
    ((sym.classes.get? subCanon).map (fun ci => ci.ancestors.contains baseCanon) |>.getD false)

/-- Whether `subCanon` is a strict subclass of `baseCanon` (`subCanon != baseCanon`). -/
public def isStrictDerivedOf (sym : SymbolTable) (subCanon baseCanon : String) : Bool :=
  subCanon != baseCanon && isDerivedFrom sym subCanon baseCanon

/-- Number of `.__base` hops from `subCanon` up to `baseCanon` (`0` if equal). -/
public def baseChainDepth (sym : SymbolTable) (subCanon baseCanon : String) : Option Nat :=
  if subCanon == baseCanon then some 0
  else
    match sym.classes.get? subCanon with
    | some ci => (ci.ancestors.findIdx? (· == baseCanon)).map (· + 1)
    | none => none

/-- Lowest common base class of `cls1` and `cls2` in the single-inheritance forest, if any. -/
public def commonAncestor? (sym : SymbolTable) (cls1 cls2 : String) : Option String :=
  if isDerivedFrom sym cls2 cls1 then some cls1
  else if isDerivedFrom sym cls1 cls2 then some cls2
  else
    match sym.classes.get? cls1 with
    | some ci1 => ci1.ancestors.find? fun a => isDerivedFrom sym cls2 a
    | none => none

/-- Check whether `enclosingCls?` (or the enclosing class of a synthesized `[this]` lambda closure)
has private member access to `declCls`. -/
public def hasClassAccess (sym : SymbolTable) (enclosingCls? : Option String) (declCls : String)
    : Bool :=
  match enclosingCls? with
  | none => false
  | some enc =>
    enc == declCls || ((sym.classes.get? enc).bind (·.friendOfClass) == some declCls)

/-- Enforce `public:` / `protected:` / `private:` member access from `enclosingCls?`. -/
public def checkMemberAccess (sym : SymbolTable) (enclosingCls? : Option String) (declCls : String)
    (acc : Access) (desc : String) : Except String Unit :=
  let effEnc? := match enclosingCls? with
    | some enc =>
      match (sym.classes.get? enc).bind (·.friendOfClass) with
      | some orig => if enc == declCls then some enc else some orig
      | none => some enc
    | none => none
  match acc with
  | .public_ => pure ()
  | .private_ =>
    if hasClassAccess sym enclosingCls? declCls then pure ()
    else throw s!"cannot access private {desc} outside class '{declCls}'"
  | .protected_ =>
    match effEnc? with
    | some enc =>
      if isDerivedFrom sym enc declCls then pure ()
      else throw s!"cannot access protected {desc} outside '{declCls}' hierarchy"
    | none =>
      throw s!"cannot access protected {desc} outside '{declCls}' hierarchy"

/-- Extract canonical class name if `t` refers to a registered class/struct/union in `sym`. -/
public def cppClassOfType? (sym : SymbolTable) (t : CppType) : Option String :=
  match t with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if sym.classes.contains nm then some nm else none
  | _ => none

/-- Whether a class requires destruction (user, subobject, or virtual destructor). -/
public def ClassInfo.needsDtor (ci : ClassInfo) : Bool :=
  ci.hasUserDtor || ci.hasSubobjDtor || ci.hasVirtualDtor

/-- True iff `ci` declares an explicitly deleted copy constructor (`C(const C &) = delete`). -/
def ClassInfo.hasDeletedCopyCtor (ci : ClassInfo) : Bool :=
  ci.ctors.any fun c =>
    c.isDeleted && match c.params with
    | [p] =>
      !p.ty.isRValRef && match p.ty.stripRef.ty with
        | .structTag [nm] _ | .named [nm] _ => nm == ci.canonName
        | _ => false
    | _ => false

/-- True iff `ci` declares an explicitly deleted move constructor (`C(C &&) = delete`). -/
public def ClassInfo.hasDeletedMoveCtor (ci : ClassInfo) : Bool :=
  ci.ctors.any fun c =>
    c.isDeleted && match c.params with
    | [p] =>
      match p.ty.ty with
      | .rvalRef inner =>
        !inner.isConst && match inner.ty with
          | .structTag [nm] _ | .named [nm] _ => nm == ci.canonName
          | _ => false
      | _ => false
    | _ => false

/-- True iff `ci` cannot be bitwise-copied by value (`optional`, `expected`, `std::min`/`max`/
`clamp`/`find`, etc.): covers move-only, RAII, deleted copy/move, and user copy/move ops. -/
public def ClassInfo.isNonTriviallyCopyable (ci : ClassInfo) : Bool :=
  ci.isMoveOnly || ci.needsDtor || ci.hasMoveCtor || ci.hasMoveAssign ||
    ci.hasCopyCtor || ci.hasCopyAssign || ci.hasDeletedCopyCtor ||
    ci.hasDeletedCopyAssign || ci.hasDeletedMoveCtor

/-- True iff `ci` participates in move-only / RAII / deleted-copy move-safety checks. -/
public def ClassInfo.isMoveSensitive (ci : ClassInfo) : Bool :=
  ci.isMoveOnly || ci.needsDtor || ci.hasMoveCtor || ci.hasDeletedCopyCtor ||
    ci.hasDeletedCopyAssign || ci.hasDeletedMoveCtor

/-- True iff `ci` is a copyable 8-byte `.regHandle` class handled by `CopySem`. -/
public def ClassInfo.isCopyableRegHandle (ci : ClassInfo) : Bool :=
  (ci.kind matches .regHandle _) && ci.hasCopyCtor && !ci.isMoveOnly

/-- Propagate an outer `const` qualifier recursively onto fixed-array element types so
`const T[N]` and array fields accessed on `const` objects have `const` elements. -/
public partial def qualTypePropagateConst (outerConst : Bool) (qt : QualType) : QualType :=
  let c := qt.isConst || outerConst
  match qt.ty with
  | .array elem n? => { ty := .array (qualTypePropagateConst c elem) n?, isConst := c }
  | _ => { qt with isConst := c }

/-- Extract `(elemTyWithConst, len?)` from an array `QualType`, propagating outer `isConst`. -/
public def arrayElemQualWithConst (arrQual : QualType) : Option (QualType × Option Nat) :=
  let base := arrQual.stripRef
  match base.ty with
  | .array elem n? => some (qualTypePropagateConst base.isConst elem, n?)
  | _ => none

/-- True iff `qt` (or its nested fixed-array element type) is a class requiring destruction. -/
public partial def qualTypeHasDtor (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.ty with
  | .array elem _ => qualTypeHasDtor sym elem
  | .structTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => ci.needsDtor
    | none => false
  | _ => false

/-- Resolve a direct or inherited field `fld` on `aggTy`, returning `(fi, baseDepth)`. -/
public def lookupClassFieldChain (sym : SymbolTable) (enclosingCls? : Option String)
    (aggTy : CppType) (fld : String) : Except String (FieldInfo × Nat) := do
  if let .anonAggregate _ flds := aggTy then
    let some fd := flds.find? (·.name == some fld)
      | throw s!"field '{fld}' not found in anonymous aggregate"
    return ({ name := fld, ty := fd.ty, bitWidth := fd.bitWidth, isMutable := fd.isMutable }, 0)
  let clsNm ← match aggTy with
    | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ => pure nm
    | other => throw s!"member access '.{fld}' on non-aggregate type {repr other}"
  let some ci := sym.classes.get? clsNm
    | throw s!"unknown aggregate '{clsNm}' in field access '.{fld}'"
  let chain := clsNm :: ci.ancestors
  let mut hit? : Option (String × FieldInfo × Nat) := none
  for idx in [:chain.length] do
    let anc := chain[idx]!
    if let some ancCi := sym.classes.get? anc then
      if let some fi := ancCi.fields.find? (fun f => f.name == fld && f.name != "__base") then
        hit? := some (anc, fi, idx)
        break
  let some (declCls, fi, depth) := hit?
    | throw s!"field '{fld}' not found in '{clsNm}'"
  checkMemberAccess sym enclosingCls? declCls fi.access s!"field '{declCls}::{fld}'"
  pure (fi, depth)

public def projectBaseExpr (base : CppExpr) (depth : Nat) (fld : String) (isArrow : Bool) : CppExpr
    :=
  if isArrow then
    if depth == 0 then .arrow base fld
    else
      let b0 := CppExpr.arrow base "__base"
      let bk := (List.range (depth - 1)).foldl (fun acc _ => .field acc "__base") b0
      .field bk fld
  else
    let bk := (List.range depth).foldl (fun acc _ => .field acc "__base") base
    .field bk fld

public def projectBaseLVal (base : CppLVal) (depth : Nat) (fld : String) : CppLVal :=
  let bk := (List.range depth).foldl (fun acc _ => .dot acc "__base") base
  .dot bk fld

public def projectArrowBaseLVal (ptr : CppExpr) (depth : Nat) (fld : String) : CppLVal :=
  if depth == 0 then .arrow ptr fld
  else
    let b0 := CppLVal.arrow ptr "__base"
    let bk := (List.range (depth - 1)).foldl (fun acc _ => .dot acc "__base") b0
    .dot bk fld

public def cppTypeOfC0Int : C0Type → CppType
  | .bool => .bool
  | .int s w => .int s w
  | .f64 => .f64
  | _ => CppType.i32

public def isArithCppTy : CppType → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

public def isIntCppTy : CppType → Bool
  | .bool | .int _ _ => true
  | _ => false

public def scopedEnumInfo? (sym : SymbolTable) : CppType → Option EnumInfo
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then some ei else none
    | none => none
  | _ => none

public def unwrapUnscopedEnum (sym : SymbolTable) (t : CppType) : CppType :=
  match t with
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then t else ei.baseTy.ty
    | none => t
  | _ => t

public def intPromoteExact : CppType → CppType
  | .bool => CppType.i32
  | .int s w => if w < 32 then CppType.i32 else .int s w
  | t => t

public def usualArithCpp (t1 t2 : CppType) : Except String CppType := do
  if t1 == .f64 || t2 == .f64 then return .f64
  let p1 := intPromoteExact t1
  let p2 := intPromoteExact t2
  match p1, p2 with
  | .int s1 n1, .int s2 n2 =>
    if s1 == s2 then pure (.int s1 (Nat.max n1 n2))
    else if !s1 && n1 >= n2 then pure p1
    else if !s2 && n2 >= n1 then pure p2
    else if s1 && n1 > n2 then pure p1
    else pure p2
  | _, _ => throw s!"invalid arithmetic operands: {repr t1}, {repr t2}"

private partial def checkPtrConstCompatAux (depth : Nat) (outerTgtConst : Bool)
    (s t : QualType) (ctxDesc : String) : Except String Unit := do
  if s.isConst && !t.isConst then
    throw s!"{ctxDesc}: cannot convert 'const T *' to non-const 'T *' (discards const qualifier)"
  if depth > 0 && !s.isConst && t.isConst && !outerTgtConst then
    throw s!"{ctxDesc}: unsafe multi-level pointer const conversion (missing intervening 'const')"
  match s.ty, t.ty with
  | .ptr s2, .ptr t2 =>
    checkPtrConstCompatAux (depth + 1) (outerTgtConst && t.isConst) s2 t2 ctxDesc
  | _, _ => pure ()

/-- Check pointer qualification conversion `srcInner *` -> `tgtInner *` per ISO C++ §7.3.6. -/
public def checkPtrConstCompat (srcInner tgtInner : QualType) (ctxDesc : String) :
    Except String Unit :=
  checkPtrConstCompatAux 0 true srcInner tgtInner ctxDesc

public partial def stripNestedPtrConst (sym : SymbolTable) : CppType → CppType
  | .ptr inner => .ptr { ty := stripNestedPtrConst sym inner.ty, isConst := false }
  | t => unwrapUnscopedEnum sym t

public def c0BuiltinRetTy? : String → Option QualType
  | "c0_rotl32" | "c0_rotr32" | "c0_clz32" | "c0_ctz32" | "c0_popcnt32" =>
    some (QualType.plain CppType.u32)
  | "c0_rotl64" | "c0_rotr64" | "c0_clz64" | "c0_ctz64" | "c0_popcnt64"
  | "c0_f64_to_bits" | "c0_f64_to_u64_sat" => some (QualType.plain CppType.u64)
  | "c0_bits_to_f64" => some (QualType.plain .f64)
  | "c0_prefetch0" | "c0_prefetch1" => some (QualType.plain .void)
  | _ => none

/-! ## Function-Pointer Sentinels & Signature Compatibility Helpers -/

public def fnNullSentinelName : String := "__cpp0_fnnull__"
public def fnRefSentinelPfx : String := "__cpp0_fnref__:"
public def fnCallSentinelPfx : String := "__cpp0_fncall__:"
def indCallCalleePrefix : String := "__c0_ind_call__"

public def mkIndCallCallee (sigTag : String) : String :=
  indCallCalleePrefix ++ sigTag

public def parseIndCallCallee? (fn : String) : Option String :=
  if fn.startsWith indCallCalleePrefix then
    some (String.ofList (fn.toList.drop indCallCalleePrefix.length))
  else none

public def fnOvSetTag : String := "__cpp0_ov_fnset"
public def methodOvSetTag : String := "__cpp0_ov_methset"

public def normFnPtrParamTy (qt : QualType) : QualType :=
  match qt.ty with
  | .array elem _ => QualType.plain (.ptr elem)
  | _ => if qt.isAnyRef then qt else { qt with isConst := false }

public def normFnPtrRetTy (qt : QualType) : QualType :=
  if qt.isAnyRef then qt else { qt with isConst := false }

public def fnPtrSigKey (retTy : QualType) (paramTys : List QualType) : String :=
  let nRet := normFnPtrRetTy retTy
  let nPs := paramTys.map normFnPtrParamTy
  let psTag := if nPs.isEmpty then "" else "_" ++ String.intercalate "_" (nPs.map mangleTypeInj)
  s!"{mangleTypeInj nRet}__{nPs.length}{psTag}"

public def mkFnNullExpr : CppExpr :=
  .call [fnNullSentinelName] true []

public def mkFnRefExpr (sigKey targetMangled : String) : CppExpr :=
  .call [s!"{fnRefSentinelPfx}{sigKey}:{targetMangled}"] true []

public def mkFnCallExpr (sigKey : String) (callee : CppExpr) (args : List CppExpr) : CppExpr :=
  .call [s!"{fnCallSentinelPfx}{sigKey}"] true (callee :: args)

partial def fnPtrQualEq (sym : SymbolTable) (a b : QualType) : Bool :=
  let canonTag? (t : CppType) : Option String :=
    match t with
    | .structTag [nm] false | .unionTag [nm] false | .enumTag [nm] false => some nm
    | .named [nm] false =>
      if sym.classes.contains nm || sym.enums.contains nm then some nm else none
    | _ => none
  if a.isConst != b.isConst then false
  else
    match canonTag? a.ty, canonTag? b.ty with
    | some na, some nb => na == nb
    | _, _ =>
      match a.ty with
      | .ptr p1 => if let .ptr p2 := b.ty then fnPtrQualEq sym p1 p2 else false
      | .ref r1 => if let .ref r2 := b.ty then fnPtrQualEq sym r1 r2 else false
      | .rvalRef r1 => if let .rvalRef r2 := b.ty then fnPtrQualEq sym r1 r2 else false
      | .array e1 l1 =>
        if let .array e2 l2 := b.ty then l1 == l2 && fnPtrQualEq sym e1 e2 else false
      | .tuple ts1 =>
        if let .tuple ts2 := b.ty then
          ts1.length == ts2.length && (ts1.zip ts2).all fun (x, y) => fnPtrQualEq sym x y
        else false
      | .optional e1 =>
        if let .optional e2 := b.ty then
          fnPtrQualEq sym { e1 with isConst := false } { e2 with isConst := false }
        else false
      | .expected o1 er1 =>
        if let .expected o2 er2 := b.ty then
          fnPtrQualEq sym { o1 with isConst := false } { o2 with isConst := false } &&
          fnPtrQualEq sym { er1 with isConst := false } { er2 with isConst := false }
        else false
      | .span e1 => if let .span e2 := b.ty then fnPtrQualEq sym e1 e2 else false
      | .fnPtr rt1 ps1 =>
        if let .fnPtr rt2 ps2 := b.ty then
          fnPtrQualEq sym (normFnPtrRetTy rt1) (normFnPtrRetTy rt2) &&
          ps1.length == ps2.length &&
          (ps1.zip ps2).all fun (x, y) => fnPtrQualEq sym (normFnPtrParamTy x) (normFnPtrParamTy y)
        else false
      | t1 => t1 == b.ty

public def fnPtrSigsMatch (sym : SymbolTable) (r1 : QualType) (ps1 : List QualType)
    (r2 : QualType) (ps2 : List QualType) : Bool :=
  fnPtrQualEq sym (normFnPtrRetTy r1) (normFnPtrRetTy r2) &&
  ps1.length == ps2.length &&
  (ps1.zip ps2).all fun (a, b) => fnPtrQualEq sym (normFnPtrParamTy a) (normFnPtrParamTy b)

/-! ## Scope & Using Helpers -/

/-- Return enclosing namespace prefixes from innermost `ns` out to global `[]`. -/
public def enclosingNsPrefixes (ns : List String) : List (List String) := Id.run do
  let mut res : List (List String) := []
  let mut cur := ns
  for _ in [:ns.length] do
    res := res ++ [cur]
    cur := cur.dropLast
  return res ++ [[]]

/-- Merge two `ScopeUsings` (inner overrides outer on maps; namespaces unioned). -/
public def ScopeUsings.merge (outer inner : ScopeUsings) : ScopeUsings := Id.run do
  let mut nsList := inner.usingNamespaces
  for p in outer.usingNamespaces do
    if !nsList.contains p then nsList := nsList ++ [p]
  let mut syms := outer.symbolImports
  for (k, v) in inner.symbolImports.toList do
    syms := syms.insert k v
  let mut locSyms := outer.localSymbolImports
  for (k, v) in inner.localSymbolImports.toList do
    locSyms := locSyms.insert k v
  let mut aliases := outer.typeAliases
  for (k, v) in inner.typeAliases.toList do
    aliases := aliases.insert k v
  return {
    usingNamespaces := nsList, symbolImports := syms
    localSymbolImports := locSyms, typeAliases := aliases
  }

/-- Collect active `ScopeUsings` visible from namespace `curNs` (merging outer to inner). -/
public def SymbolTable.activeUsings (sym : SymbolTable) (curNs : List String) : ScopeUsings :=
  let prefixes := (enclosingNsPrefixes curNs).reverse
  prefixes.foldl (fun acc p =>
    match sym.nsUsings.get? (manglePath p) with
    | some u => acc.merge u
    | none => acc) {}

private def lookupUniqueInUsingNs {α : Type} [BEq α] (label : String) (name : String)
    (usingNs : List (List String)) (lookup : List String → Option α) :
    Except String (Option α) := do
  let mut hits : List (List String × α) := []
  for ns in usingNs do
    if let some v := lookup ns then
      if !hits.any (fun (_, prev) => prev == v) then
        hits := hits ++ [(ns, v)]
  match hits with
  | [] => pure none
  | [(_, v)] => pure (some v)
  | _ =>
    let nsStrs := hits.map fun (p, _) => String.intercalate "::" p
    throw (s!"ambiguous unqualified {label} '{name}' via 'using namespace' " ++
      s!"(found in: {String.intercalate ", " nsStrs})")

private def resolveQualifiedTarget {α : Type} (curNs : List String) (isGlobal : Bool)
    (path : List String) (lookupInNs : List String → String → Option α) : Option α :=
  match path.reverse with
  | [] => none
  | last :: revInit =>
    let nsRel := revInit.reverse
    if isGlobal then
      lookupInNs nsRel last
    else
      (enclosingNsPrefixes curNs).findSome? fun pfx => lookupInNs (pfx ++ nsRel) last

private def lookupDirectType (sym : SymbolTable) (ns : List String) (nm : String) :
    Option QualType :=
  let key := manglePath ns
  if let some cls := (sym.nsClasses.get? key).bind (·.get? nm) then
    let isU := (sym.classes.get? cls).map (·.isUnion) |>.getD false
    some (QualType.plain (if isU then .unionTag [cls] false else .structTag [cls] false))
  else if let some enm := (sym.nsEnums.get? key).bind (·.get? nm) then
    some (QualType.plain (.enumTag [enm] false))
  else
    (sym.nsTypes.get? key).bind (·.get? nm)

/-- Resolve a `using ns::sym;` import path across enclosing namespaces before falling back to
`curNs ++ path`. -/
public def resolveSymbolImportPath (sym : SymbolTable) (curNs path : List String)
    (isG : Bool) : List String :=
  if isG then path
  else
    let shortNm := path.getLastD ""
    let cand? := (enclosingNsPrefixes curNs).findSome? fun pfx =>
      let nsP := pfx ++ path.dropLast
      let k := manglePath nsP
      if ((sym.nsFns.get? k).bind (·.get? shortNm)).isSome ||
         ((sym.nsClasses.get? k).bind (·.get? shortNm)).isSome ||
         ((sym.nsEnums.get? k).bind (·.get? shortNm)).isSome ||
         ((sym.nsTypes.get? k).bind (·.get? shortNm)).isSome ||
         ((sym.nsConsts.get? k).bind (·.get? shortNm)).isSome then
        some (pfx ++ path)
      else none
    cand?.getD (curNs ++ path)

/-- Resolve a type name (qualified or unqualified) in scope `(curNs, usings)`. -/
private def lookupUnqualWithPerScopeImports {α : Type} (sym : SymbolTable)
    (curNs : List String) (usings : ScopeUsings) (nm : String)
    (lookup : List String → String → Option α) : Option α := Id.run do
  if let some targetPath := usings.localSymbolImports.get? nm then
    if let some v := resolveQualifiedTarget [] true targetPath lookup then
      return some v
  let nsActive := sym.activeUsings curNs
  if let some targetPath := usings.symbolImports.get? nm then
    if nsActive.symbolImports.get? nm != some targetPath then
      if let some v := resolveQualifiedTarget [] true targetPath lookup then
        return some v
  for pfx in enclosingNsPrefixes curNs do
    if let some v := lookup pfx nm then
      return some v
    if let some scopeU := sym.nsUsings.get? (manglePath pfx) then
      if let some targetPath := scopeU.symbolImports.get? nm then
        if let some v := resolveQualifiedTarget [] true targetPath lookup then
          return some v
  return none

def resolveNamedTypeInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option QualType) := do
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path (lookupDirectType sym))
  else
    let some nm := path.head? | return none
    if let some t := usings.typeAliases.get? nm then
      return some t
    if let some t := lookupUnqualWithPerScopeImports sym curNs usings nm (lookupDirectType sym) then
      return some t
    lookupUniqueInUsingNs "type" nm usings.usingNamespaces fun ns =>
      lookupDirectType sym ns nm

/-- Resolve all named types, aliases, and nested qualifiers inside `qt` in scope. -/
public partial def resolveTypeInScope (sym : SymbolTable) (curNs : List String) (usings
    : ScopeUsings)
    (qt : QualType) (fuel : Nat := 64) : Except String QualType := do
  if fuel == 0 then
    throw s!"cyclic type alias while resolving {repr qt}"
  let mergeC (c1 : Bool) (t : QualType) : QualType := { t with isConst := c1 || t.isConst }
  let finishResolved (resolved : QualType) : Except String QualType :=
    let merged := mergeC qt.isConst resolved
    match merged.ty with
    | .structTag [c] false | .unionTag [c] false =>
      if sym.classes.contains c || merged == qt then pure merged
      else resolveTypeInScope sym curNs usings merged (fuel - 1)
    | .enumTag [e] false =>
      if sym.enums.contains e || merged == qt then pure merged
      else resolveTypeInScope sym curNs usings merged (fuel - 1)
    | _ =>
      if merged == qt then pure merged
      else resolveTypeInScope sym curNs usings merged (fuel - 1)
  match qt.ty with
  | .void | .bool | .int _ _ | .f64 | .auto | .nullptrTy => pure qt
  | .ptr e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .ptr e', isConst := qt.isConst }
  | .ref e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .ref e', isConst := false }
  | .rvalRef e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .rvalRef e', isConst := false }
  | .array e len? =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .array e' len?, isConst := qt.isConst }
  | .tuple ts =>
    let ts' ← ts.mapM fun t => resolveTypeInScope sym curNs usings t (fuel - 1)
    pure { ty := .tuple ts', isConst := qt.isConst }
  | .optional e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .optional e', isConst := qt.isConst }
  | .expected ok err =>
    let ok' ← resolveTypeInScope sym curNs usings ok (fuel - 1)
    let err' ← resolveTypeInScope sym curNs usings err (fuel - 1)
    pure { ty := .expected ok' err', isConst := qt.isConst }
  | .span e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .span e', isConst := qt.isConst }
  | .uniquePtr e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .uniquePtr e', isConst := qt.isConst }
  | .boringArray e =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .boringArray e', isConst := qt.isConst }
  | .inplaceVector e cap =>
    let e' ← resolveTypeInScope sym curNs usings e (fuel - 1)
    pure { ty := .inplaceVector e' cap, isConst := qt.isConst }
  | .fnPtr ret ps =>
    let ret0 ← resolveTypeInScope sym curNs usings ret (fuel - 1)
    let ret' := if ret0.isAnyRef then ret0 else { ret0 with isConst := false }
    let ps' ← ps.mapM fun p => do
      let p0 ← resolveTypeInScope sym curNs usings p (fuel - 1)
      match p0.ty with
      | .array elem _ => pure (QualType.plain (.ptr elem))
      | _ => pure (if p0.isAnyRef then p0 else { p0 with isConst := false })
    pure { ty := .fnPtr ret' ps', isConst := qt.isConst }
  | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ =>
    throw s!"internal error: uninstantiated template type reached Pass 1: {repr qt}"
  | .anonAggregate isU flds =>
    let flds' ← flds.mapM fun f => do
      pure { f with ty := ← resolveTypeInScope sym curNs usings f.ty (fuel - 1) }
    pure { ty := .anonAggregate isU flds', isConst := qt.isConst }
  | .named path isG =>
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => finishResolved resolved
    | none =>
      if !isG && path.length == 1 && sym.classes.contains path.head! then
        let ci := sym.classes.get! path.head!
        let tag := if ci.isUnion then CppType.unionTag [ci.canonName] false
          else CppType.structTag [ci.canonName] false
        return { ty := tag, isConst := qt.isConst }
      if !isG && path.length == 1 && sym.enums.contains path.head! then
        return { ty := .enumTag path false, isConst := qt.isConst }
      throw s!"unknown type '{if isG then "::" else ""}{String.intercalate "::" path}'"
  | .structTag path isG =>
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => finishResolved resolved
    | none =>
      if !isG && path.length == 1 && sym.classes.contains path.head! then
        return qt
      throw s!"unknown struct/class '{String.intercalate "::" path}'"
  | .unionTag path isG =>
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => finishResolved resolved
    | none =>
      if !isG && path.length == 1 && sym.classes.contains path.head! then
        return qt
      throw s!"unknown union '{String.intercalate "::" path}'"
  | .enumTag path isG =>
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => finishResolved resolved
    | none =>
      if !isG && path.length == 1 && sym.enums.contains path.head! then
        return qt
      throw s!"unknown enum '{String.intercalate "::" path}'"

/-- Resolve a class/struct canonical name in scope. -/
public def resolveClassInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option String) := do
  let lookup (ns : List String) (nm : String) : Option String :=
    (sym.nsClasses.get? (manglePath ns)).bind (·.get? nm)
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path lookup)
  else
    let some nm := path.head? | return none
    if let some c := lookupUnqualWithPerScopeImports sym curNs usings nm lookup then
      return some c
    lookupUniqueInUsingNs "class" nm usings.usingNamespaces fun ns => lookup ns nm

/-- Resolve an enum canonical name in scope. -/
def resolveEnumInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option String) := do
  let lookup (ns : List String) (nm : String) : Option String :=
    (sym.nsEnums.get? (manglePath ns)).bind (·.get? nm)
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path lookup)
  else
    let some nm := path.head? | return none
    if let some e := lookupUnqualWithPerScopeImports sym curNs usings nm lookup then
      return some e
    lookupUniqueInUsingNs "enum" nm usings.usingNamespaces fun ns => lookup ns nm

/-- Resolve a compile-time constant (`EnumClass::Item`, `Cls::CONST`, `ns::CONST`, or
unqualified `CONST` via enclosing namespaces + `using`). -/
public def resolveConstInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option (QualType × Int)) := do
  let lookupNsConst (ns : List String) (nm : String) : Option (QualType × Int) :=
    (sym.nsConsts.get? (manglePath ns)).bind (·.get? nm)
  if path.length >= 2 then
    let ownerPath := path.dropLast
    let itemNm := path.getLast!
    -- Check `Enum::Item` (scoped or unscoped enum)
    if let some enmCanon ← resolveEnumInScope sym curNs usings ownerPath isGlobal then
      if let some einfo := sym.enums.get? enmCanon then
        if let some v := einfo.items.get? itemNm then
          let ty : QualType :=
            if einfo.isScoped then QualType.mkConst (.enumTag [enmCanon] false)
            else { einfo.baseTy with isConst := true }
          return some (ty, v)
    -- Check `Class::STATIC_CONST`
    if let some clsCanon ← resolveClassInScope sym curNs usings ownerPath isGlobal then
      if let some cinfo := sym.classes.get? clsCanon then
        if let some cv := cinfo.consts.get? itemNm then
          return some cv
    -- Check `ns::CONST`
    pure (resolveQualifiedTarget curNs isGlobal path lookupNsConst)
  else
    let some nm := path.head? | return none
    if isGlobal then
      return lookupNsConst [] nm
    if let some cv := lookupUnqualWithPerScopeImports sym curNs usings nm lookupNsConst then
      return some cv
    lookupUniqueInUsingNs "constant" nm usings.usingNamespaces fun ns => lookupNsConst ns nm

/-- Resolve a free function stem (or unmangled `extern "C"` name) in scope. -/
public def resolveFnStemInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option String) := do
  let lookup (ns : List String) (nm : String) : Option String :=
    (sym.nsFns.get? (manglePath ns)).bind (·.get? nm)
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path lookup)
  else
    let some nm := path.head? | return none
    if let some f := lookupUnqualWithPerScopeImports sym curNs usings nm lookup then
      return some f
    lookupUniqueInUsingNs "function" nm usings.usingNamespaces fun ns => lookup ns nm

/-! ## Preliminary C0 Layout Environment & Compile-Time Constant Evaluation -/

private def symEnumBase? (sym : SymbolTable) (p : List String) : Option QualType :=
  match p with
  | [nm] => (sym.enums.get? nm).map (·.baseTy)
  | _ => none

private def symAggRef? (sym : SymbolTable) (p : List String) : Option C0Type :=
  match p with
  | [nm] => (sym.classes.get? nm).map fun ci => if ci.isUnion then .unionRef nm else .structRef nm
  | _ => none

/-- Build a `C0.LayoutEnv` from all structs/classes/unions registered so far in `sym`. -/
public def buildCppLayoutEnv (sym : SymbolTable) : LayoutEnv := Id.run do
  let mut structs : Std.HashMap String AggregateLayout := {}
  let mut unions : Std.HashMap String AggregateLayout := {}
  for (nm, ci) in sym.classes.toList do
    if ci.sizeBytes > 0 || !ci.fields.isEmpty then
      let lay : AggregateLayout := {
        isUnion := ci.isUnion, size := ci.sizeBytes, align := ci.alignBytes
        fields := ci.fieldLocs
      }
      if ci.isUnion then unions := unions.insert nm lay
      else structs := structs.insert nm lay
  return { structs, unions }

/-- Construct a `ConstEvalScope` backed by `sym` at `(curNs, usings)`. -/
public def SymbolTable.toConstEvalScope (sym : SymbolTable) (curNs : List String) (usings
    : ScopeUsings)
    (extraConsts : Std.HashMap String Int := {}) (allowFnCalls : Bool := false)
    (checkQualLocals : Bool := false) (refAsPtr : Bool := true) : ConstEvalScope :=
  let scopeFor (fnNs? : Option (List String)) : List String × ScopeUsings :=
    let ns := fnNs?.getD curNs
    (ns, if fnNs?.isSome then sym.activeUsings ns else usings)
  {
    layoutEnv := buildCppLayoutEnv sym
    lookupEnumBase := symEnumBase? sym
    resolveAggRef? := symAggRef? sym
    resolveType := fun fnNs? qt =>
      let (ns, us) := scopeFor fnNs?
      resolveTypeInScope sym ns us qt
    lookupConst := fun fnNs? path isG _ =>
      let (ns, us) := scopeFor fnNs?
      (resolveConstInScope sym ns us path isG).map fun res? =>
        res?.map fun (cty, v) => (some cty, v)
    lookupSizeofSym? := fun fnNs? path isG =>
      let (ns, us) := scopeFor fnNs?
      match resolveConstInScope sym ns us path isG with
      | .ok (some (cty, _)) => some cty
      | _ =>
        match resolveFnStemInScope sym ns us path isG with
        | .ok (some canon) =>
          (sym.constTables.get? canon).map fun (et, n) =>
            QualType.mkConst (.array et (some n))
        | _ => none
    extraIntLocals := extraConsts
    refAsPtr
    allowFnCalls
    checkQualLocals
    realFnPtr := sym.realFnPtr
  }

/-- Convert a resolved `QualType` to raw `C0Type` for layout computation (`sizeof`/`offsetof`). -/
public def qualTypeToLayoutC0Type (sym : SymbolTable) (qt : QualType) : Except String C0Type :=
  constQualTypeToC0TypeCore {} id (symEnumBase? sym) qt (resolveAggRef? := symAggRef? sym)
    (refAsPtr := true) (realFnPtr := sym.realFnPtr)

/-- Normalize integer constant `v` to match the width and signedness of C++ type `qt`. -/
public def normalizeIntConstForTy (sym : SymbolTable) (qt : QualType) (v : Int) : Int :=
  normalizeConstForTyCore id (symEnumBase? sym) qt v none sym.realFnPtr

/-- Construct the C0-typed literal/cast expression for compile-time constant `val`. -/
public def mkConstLiteralExpr (sym : SymbolTable) (cty : QualType) (val : Int) : CppExpr :=
  mkTypedConstExprCore id (symEnumBase? sym) cty val

/-- Convert `(qt, v)` into a typed C99/C++ `ConstInt` using `sym` enum underlying types. -/
public def constIntOfQualType (sym : SymbolTable) (qt : QualType) (v : Int) : ConstInt :=
  constIntOfQualTypeCore id (symEnumBase? sym) qt v none sym.realFnPtr

/-- Check whether `s` contains a `continue` belonging to an enclosing loop (not nested loops). -/
public partial def stmtHasUnnestedContinue : CppStmt → Bool
  | .continueStmt => true
  | .block ss => ss.any stmtHasUnnestedContinue
  | .ifStmt _ t e? => stmtHasUnnestedContinue t || (e?.any stmtHasUnnestedContinue)
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasUnnestedContinue
  | .labelStmt _ inner => stmtHasUnnestedContinue inner
  | _ => false

/-- Rewrite unnested `continue` statements in `s` into `goto lbl` (preserving nested loops). -/
public partial def rewriteUnnestedContinue (lbl : String) (s : CppStmt) : CppStmt :=
  match s with
  | .continueStmt => .gotoStmt lbl
  | .block ss => .block (ss.map (rewriteUnnestedContinue lbl))
  | .ifStmt c t e? =>
    .ifStmt c (rewriteUnnestedContinue lbl t) (e?.map (rewriteUnnestedContinue lbl))
  | .switchStmt sc arms =>
    .switchStmt sc (arms.map fun a => { a with body := a.body.map (rewriteUnnestedContinue lbl) })
  | .labelStmt l inner => .labelStmt l (rewriteUnnestedContinue lbl inner)
  | other => other

/-- Build a sound `do { ... } while (cond)` lowering when `cond` produced hoisted pre-statements
`cPre`, redirecting any unnested `continue` statements to a forward label before `cPre`. -/
public def buildHoistedDoWhileStmt {m : Type → Type} [Monad m] (freshTmp : String → m String)
    (b' : CppStmt) (cPre : List CppStmt) (c' : CppExpr) : m CppStmt := do
  let bodyStmts := match b' with | .block xs => xs | one => [one]
  if cPre.isEmpty then
    pure (.doWhileStmt b' c')
  else
    let cVar ← freshTmp "dwc"
    let declC := CppStmt.decl (QualType.plain .bool) cVar (.expr (.boolLit false))
    if stmtHasUnnestedContinue b' then
      let lbl ← freshTmp "dwl"
      let b2 := rewriteUnnestedContinue lbl (.block bodyStmts)
      let bodyAll := [b2, .labelStmt lbl .empty] ++ cPre ++ [.assign (.var cVar) none c']
      pure (.block [declC, .doWhileStmt (.block bodyAll) (.var cVar)])
    else
      let bodyAll := bodyStmts ++ cPre ++ [.assign (.var cVar) none c']
      pure (.block [declC, .doWhileStmt (.block bodyAll) (.var cVar)])

/-- Evaluate a C++0 integer constant expression with exact C++ signedness & width in scope
`(curNs, usings)`. -/
def evalCppConstTyped (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (extraConsts : Std.HashMap String Int := {}) (e : CppExpr) : Except String ConstInt :=
  evalConstTypedWithScope (sym.toConstEvalScope curNs usings extraConsts (allowFnCalls := false))
    curNs none {} 2048 e

/-- Evaluate a C++0 integer constant expression in scope `(curNs, usings)`. -/
public def evalCppConstInt (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (extraConsts : Std.HashMap String Int := {}) (e : CppExpr) : Except String Int := do
  pure (← evalCppConstTyped sym curNs usings extraConsts e).val

/-! ## `extern "C"` & Signature Validation -/

private partial def checkExternCType (fnName : String) (qt : QualType) : Except String Unit :=
  match qt.ty with
  | .ref _ | .rvalRef _ =>
    throw s!"extern \"C\" function '{fnName}' cannot use C++ reference type 'T&' in its signature"
  | .span elem => checkExternCType fnName elem
  | .optional _ | .expected _ _
  | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ =>
    throw s!"extern \"C\" function '{fnName}' cannot use C++ template type in its signature"
  | .auto =>
    throw s!"extern \"C\" function '{fnName}' cannot use 'auto' in its signature"
  | .ptr inner => checkExternCType fnName inner
  | .tuple ts => ts.forM (checkExternCType fnName)
  | _ => pure ()

/-- Infer the resolved `const` type of a `constexpr auto` initializer given evaluated `val`. -/
public def inferConstexprAutoType (sym : SymbolTable) (curNs : List String)
    (usings : ScopeUsings) (e : CppExpr) (val : Int) : QualType :=
  match e with
  | .boolLit _ => QualType.mkConst .bool
  | .intLit v suf isDec =>
    match intLitType v suf isDec with
    | .int s w => QualType.mkConst (.int s w)
    | _ => QualType.mkConst CppType.i32
  | .var nm =>
    match resolveConstInScope sym curNs usings [nm] false with
    | .ok (some (ty, _)) => { ty with isConst := true }
    | _ => QualType.mkConst (if val >= -(2^31) && val < 2^31 then CppType.i32 else CppType.i64)
  | .qualVar path isG =>
    match resolveConstInScope sym curNs usings path isG with
    | .ok (some (ty, _)) => { ty with isConst := true }
    | _ => QualType.mkConst (if val >= -(2^31) && val < 2^31 then CppType.i32 else CppType.i64)
  | .cast ct _ | .staticCast ct _ | .reinterpretCast ct _ =>
    let rty := (resolveTypeInScope sym curNs usings ct).toOption.getD ct
    { rty with isConst := true }
  | _ =>
    if val >= -(2^31) && val < 2^31 then QualType.mkConst CppType.i32
    else QualType.mkConst CppType.i64

private def isSimpleSroaScalar (sym : SymbolTable) (qt : QualType) : Bool :=
  match qt.ty with
  | .bool | .int _ _ | .ptr _ => true
  | .enumTag _ _ => true
  | .structTag [nm] _ =>
    match sym.classes.get? nm with
    | some ci =>
      !ci.isPolymorphic &&
        (ci.sizeBytes == 1 || ci.sizeBytes == 2 || ci.sizeBytes == 4 || ci.sizeBytes == 8)
    | none => false
  | _ => false

private def classifyClassKind (sym : SymbolTable) (isUnion : Bool) (sizeBytes : Nat)
    (fields : List FieldInfo) : ClassKind :=
  if fields.any (·.isMutable) then
    .memOnly
  else if !isUnion && (sizeBytes == 1 || sizeBytes == 2 || sizeBytes == 4 || sizeBytes == 8) then
    .regHandle sizeBytes
  else if !isUnion && !fields.isEmpty && fields.length ≤ 7 &&
      fields.all (fun f => f.bitWidth.isNone && isSimpleSroaScalar sym f.ty) then
    .sroa (fields.map fun f => (f.name, f.ty))
  else
    .memOnly

def paramSigsEqual (a b : List ParamDecl) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) =>
    { pa.ty with isConst := false } == { pb.ty with isConst := false }

private def outOfLineClassScope (sym : SymbolTable) (curNs : List String)
    (activeU : ScopeUsings) (clsCanon : String) : List String × ScopeUsings :=
  match sym.classes.get? clsCanon with
  | some ci =>
    let clsNs := if curNs.isEmpty then ci.nsPath else curNs
    let clsU := activeU.merge ((sym.activeUsings ci.nsPath).merge { typeAliases := ci.typeAliases })
    (clsNs, clsU)
  | none => (curNs, activeU)

/-! ## Pass 1 Driver: `resolveNamespacesAndCollect` -/

private partial def declsHaveObjFeatures (decls : List CppDecl) : Bool :=
  decls.any fun
    | .namespaceDecl _ inner | .externCDecl inner => declsHaveObjFeatures inner
    | .classDecl cd =>
      !cd.bases.isEmpty || cd.isFinal ||
      cd.methods.any (fun m => m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual) ||
      (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal || d.isPureVirtual)
        |>.getD false)
    | _ => false

private structure CollectState where
  sym : SymbolTable := {}
  flatDecls : List CppDecl := []
  typeOrigins : Std.HashMap String (List String) := {}
  valOrigins : Std.HashMap String (List String) := {}
  deferAsserts : Bool := false

private abbrev CollectM := StateT CollectState (Except String)

private def checkUniqueOrigin (isType : Bool) (canon : String) (rawPath : List String) :
    CollectM Unit := do
  let st ← get
  let tbl := if isType then st.typeOrigins else st.valOrigins
  if let some prev := tbl.get? canon then
    if prev != rawPath then
      let p1 := String.intercalate "::" prev
      let p2 := String.intercalate "::" rawPath
      throw s!"C++0 mangled identifier collision between '{p1}' and '{p2}' at '{canon}'"
  else
    set (if isType then { st with typeOrigins := st.typeOrigins.insert canon rawPath }
         else { st with valOrigins := st.valOrigins.insert canon rawPath })

private def addNsEntry {α : Type} (m : Std.HashMap String (Std.HashMap String α))
    (nsKey k : String) (v : α) : Std.HashMap String (Std.HashMap String α) :=
  let sub := m.getD nsKey {}
  m.insert nsKey (sub.insert k v)

private def collectConstTableDecl (curNs : List String) (td : CppConstTableDecl) :
    CollectM Unit := do
  let nsKey := manglePath curNs
  let st ← get
  let activeU := st.sym.activeUsings curNs
  let elemTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU td.elemTy)
  let canon := manglePath (curNs ++ [td.name])
  checkUniqueOrigin false canon (curNs ++ [td.name])
  let initLen := match td.strInit with
    | some s => s.utf8ByteSize
    | none => td.init.length
  let tblLen ← match td.lenExpr with
    | some le =>
      let n ← MonadExcept.ofExcept (evalCppConstInt st.sym curNs activeU {} le)
      if n ≤ 0 then
        throw s!"constant table '{td.name}' length must be positive, got {n}"
      let expLen := n.toNat
      if initLen > expLen then
        match td.strInit with
        | some _ =>
          throw s!"initializer-string too long ({initLen} > {expLen}) for '{td.name}'"
        | none =>
          throw s!"excess elements ({initLen} > {expLen}) in constant table '{td.name}'"
      pure expLen
    | none =>
      pure (match td.strInit with | some _ => initLen + 1 | none => initLen)
  let td' := { td with elemTy, name := canon }
  modify fun st => {
    st with
    sym := {
      st.sym with
      constTables := st.sym.constTables.insert canon (elemTy, tblLen)
      nsFns := addNsEntry st.sym.nsFns nsKey td.name canon
    }
    flatDecls := st.flatDecls ++ [.constTable td']
  }

private partial def collectOne (curNs : List String) (inExternC : Bool) : CppDecl → CollectM Unit
    | .namespaceDecl path inner => do
      for d in inner do collectOne (curNs ++ path) inExternC d
    | .externCDecl inner => do
      for d in inner do collectOne curNs true d
    | .pragma p =>
      modify fun st => { st with flatDecls := st.flatDecls ++ [.pragma p] }
    | .staticAssert c msg => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      if st.deferAsserts then
        modify fun st => {
          st with
          sym := {
            st.sym with
            deferredStaticAsserts :=
              st.sym.deferredStaticAsserts ++ [(curNs, activeU, c, msg)]
          }
          flatDecls := st.flatDecls ++ [.staticAssert (.intLit 1 .none true) msg]
        }
      else
        let v ← MonadExcept.ofExcept (evalCppConstInt st.sym curNs activeU {} c)
        if v == 0 then
          throw s!"static assertion failed: \"{msg}\""
        modify fun st =>
          { st with flatDecls := st.flatDecls ++ [.staticAssert (.intLit 1 .none true) msg] }
    | .usingDecl u => do
      let nsKey := manglePath curNs
      let st ← get
      let curU := st.sym.nsUsings.getD nsKey {}
      let activeU := st.sym.activeUsings curNs
      match u with
      | .namespaceDirective path isG =>
        let tgt :=
          if isG then path
          else
            -- Check if `path` exists as a child of an enclosing namespace; else treat as root path
            let cand? := (enclosingNsPrefixes curNs).findSome? fun pfx =>
              let full := pfx ++ path
              let k := manglePath full
              if st.sym.nsFns.contains k || st.sym.nsTypes.contains k ||
                 st.sym.nsClasses.contains k || st.sym.nsEnums.contains k ||
                 st.sym.nsConsts.contains k then some full
              else none
            cand?.getD path
        let curU' := {
          curU with
          usingNamespaces :=
            if curU.usingNamespaces.contains tgt then curU.usingNamespaces
            else curU.usingNamespaces ++ [tgt]
        }
        modify fun st =>
          { st with sym := { st.sym with nsUsings := st.sym.nsUsings.insert nsKey curU' } }
      | .symbolImport path isG =>
        let some shortNm := path.getLast? | throw "empty 'using' symbol import"
        let resolvedPath := resolveSymbolImportPath st.sym curNs path isG
        let curU' := { curU with symbolImports := curU.symbolImports.insert shortNm resolvedPath }
        modify fun st =>
          { st with sym := { st.sym with nsUsings := st.sym.nsUsings.insert nsKey curU' } }
      | .typeAlias alias target =>
        let rty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU target)
        let canonAlias := manglePath (curNs ++ [alias])
        modify fun st => {
          st with
          sym := {
            st.sym with
            nsTypes := addNsEntry st.sym.nsTypes nsKey alias rty
            typedefs := st.sym.typedefs.insert canonAlias rty
          }
        }
    | .typedefDecl alias target => do
      let nsKey := manglePath curNs
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let rty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU target)
      let canonAlias := manglePath (curNs ++ [alias])
      modify fun st => {
        st with
        sym := {
          st.sym with
          nsTypes := addNsEntry st.sym.nsTypes nsKey alias rty
          typedefs := st.sym.typedefs.insert canonAlias rty
        }
      }
    | .enumDecl ed => do
      let nsKey := manglePath curNs
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let baseTy ← match ed.baseTy with
        | some bt =>
          let r ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU bt)
          match r.ty with
          | .int _ _ => pure r
          | _ => throw s!"enum underlying type must be an integer type, got {repr r}"
        | none => pure (QualType.plain CppType.i32)
      let mut itemsMap : Std.HashMap String Int := {}
      let mut localConsts : Std.HashMap String Int := {}
      let mut nextVal : Int := 0
      for it in ed.items do
        let vRaw ← match it.val with
          | some e => MonadExcept.ofExcept (evalCppConstInt st.sym curNs activeU localConsts e)
          | none => pure nextVal
        let v := normalizeIntConstForTy st.sym baseTy vRaw
        itemsMap := itemsMap.insert it.name v
        localConsts := localConsts.insert it.name v
        nextVal := v + 1
      let rawName := ed.name.getD "__anon_enum"
      let canonName := manglePath (curNs ++ [rawName])
      if ed.name.isSome then
        checkUniqueOrigin true canonName (curNs ++ [rawName])
      let einfo : EnumInfo := { canonName, isScoped := ed.isScoped, baseTy, items := itemsMap }
      if !ed.isScoped then
        for it in ed.items do
          checkUniqueOrigin false (manglePath (curNs ++ [it.name])) (curNs ++ [it.name])
      modify fun st => Id.run do
        let mut s := st.sym
        if ed.name.isSome then
          s := {
            s with
            enums := s.enums.insert canonName einfo
            nsEnums := addNsEntry s.nsEnums nsKey rawName canonName
          }
        if !ed.isScoped then
          for it in ed.items do
            let v := itemsMap.getD it.name 0
            let cty := { baseTy with isConst := true }
            let cCanon := manglePath (curNs ++ [it.name])
            s := {
              s with
              nsConsts := addNsEntry s.nsConsts nsKey it.name (cty, v)
              consts := s.consts.insert cCanon (cty, v)
            }
        return { st with sym := s }
    | .constexprDecl cd => do
      let nsKey := manglePath curNs
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let rawVal ← MonadExcept.ofExcept (evalCppConstInt st.sym curNs activeU {} cd.init)
      let ty ←
        if cd.ty.ty == .auto then
          pure (inferConstexprAutoType st.sym curNs activeU cd.init rawVal)
        else
          let r ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU cd.ty)
          pure { r with isConst := true }
      let val := normalizeIntConstForTy st.sym ty rawVal
      let canon := manglePath (curNs ++ [cd.name])
      checkUniqueOrigin false canon (curNs ++ [cd.name])
      modify fun st => {
        st with
        sym := {
          st.sym with
          nsConsts := addNsEntry st.sym.nsConsts nsKey cd.name (ty, val)
          consts := st.sym.consts.insert canon (ty, val)
        }
      }
    | .classDecl cd => do
      let nsKey := manglePath curNs
      let canonName := manglePath (curNs ++ [cd.name])
      checkUniqueOrigin true canonName (curNs ++ [cd.name])
      -- Pre-register class name so self-referential pointer fields resolve cleanly
      modify fun st =>
        let prev? := st.sym.classes.get? canonName
        let initCi : ClassInfo := prev?.getD {
          canonName, nsPath := curNs, rawName := cd.name
          isClass := cd.isClass, isUnion := cd.isUnion
        }
        {
          st with
          sym := {
            st.sym with
            classes := st.sym.classes.insert canonName initCi
            nsClasses := addNsEntry st.sym.nsClasses nsKey cd.name canonName
          }
        }
      if cd.isForwardDecl then return
      let st ← get
      let activeU := st.sym.activeUsings curNs
      -- Resolve class-scoped type aliases and static constexprs
      let mut clsAliases : Std.HashMap String QualType := {}
      let mut clsUsings := activeU
      for (anm, aty) in cd.typeAliases do
        let rty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs clsUsings aty)
        clsAliases := clsAliases.insert anm rty
        clsUsings := { clsUsings with typeAliases := clsUsings.typeAliases.insert anm rty }
      let mut clsConsts : Std.HashMap String (QualType × Int) := {}
      let mut extraC : Std.HashMap String Int := {}
      for c in cd.consts do
        let vRaw ← MonadExcept.ofExcept (evalCppConstInt st.sym curNs clsUsings extraC c.init)
        let ty ←
          if c.ty.ty == .auto then
            pure (inferConstexprAutoType st.sym curNs clsUsings c.init vRaw)
          else
            let r ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs clsUsings c.ty)
            pure { r with isConst := true }
        let v := normalizeIntConstForTy st.sym ty vRaw
        clsConsts := clsConsts.insert c.name (ty, v)
        extraC := extraC.insert c.name v
      -- Resolve field types
      let mut resFields : List CppFieldDecl := []
      let mut fieldInfos : List FieldInfo := []
      let mut c0FieldDecls : List FieldDecl := []
      for f in cd.fields do
        let rty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs clsUsings f.ty)
        resFields := resFields ++ [{ f with ty := rty }]
        if let some fnm := f.name then
          fieldInfos := fieldInfos ++ [{
            name := fnm, ty := rty, bitWidth := f.bitWidth, access := f.access
            isMutable := f.isMutable
          }]
        let c0ty ← MonadExcept.ofExcept (qualTypeToLayoutC0Type st.sym rty)
        c0FieldDecls := c0FieldDecls ++ [{ name := f.name, ty := c0ty, bitWidth := f.bitWidth }]
      -- Compute SysV LP64 size/alignment via C0.Layout.layoutAggregate
      let lenv := buildCppLayoutEnv st.sym
      let (szBytes, alBytes, fLocs) ←
        if c0FieldDecls.isEmpty then pure (1, 1, [])
        else
          let lay ← MonadExcept.ofExcept (layoutAggregate lenv cd.isUnion c0FieldDecls)
          pure (lay.size, lay.align, lay.fields)
      let kind := classifyClassKind st.sym cd.isUnion szBytes fieldInfos
      let ci : ClassInfo := {
        canonName, nsPath := curNs, rawName := cd.name
        isClass := cd.isClass, isUnion := cd.isUnion, isFinal := cd.isFinal
        kind, sizeBytes := szBytes, alignBytes := alBytes, fieldLocs := fLocs
        fields := fieldInfos
        hasUserDtor := cd.dtor.isSome
        consts := clsConsts, typeAliases := clsAliases
        isLambdaClosure := cd.isLambdaClosure, friendOfClass := cd.friendOfClass
      }
      let resAliases := cd.typeAliases.map fun (anm, aty) =>
        (anm, clsAliases.getD anm aty)
      let resConsts := cd.consts.map fun c =>
        match clsConsts.get? c.name with
        | some (cty, cv) => { c with ty := cty, init := mkConstLiteralExpr st.sym cty cv }
        | none => c
      let mut promotedCallMethods : List MethodDecl := []
      let mut keptOps : List OperatorDecl := []
      for od in cd.operators do
        if od.op == .call then
          if od.isStatic then
            throw s!"member operator() on '{canonName}' cannot be declared 'static'"
          promotedCallMethods := promotedCallMethods ++ [{
            name := "__op_call", retTy := od.retTy, params := od.params, body := od.body
            access := od.access, isConst := od.isConst, isStatic := false
            isInline := od.isInline, inlineAttr := od.inlineAttr
          }]
        else
          keptOps := keptOps ++ [od]
      let flatCd : ClassDecl := {
        cd with
        name := canonName, fields := resFields, typeAliases := resAliases, consts := resConsts
        methods := cd.methods ++ promotedCallMethods, operators := keptOps
      }
      modify fun st => Id.run do
        let mut s := st.sym
        s := { s with classes := s.classes.insert canonName ci }
        for (anm, rty) in clsAliases.toList do
          s := { s with nsTypes := addNsEntry s.nsTypes canonName anm rty }
        for (cnm, cv) in clsConsts.toList do
          s := { s with nsConsts := addNsEntry s.nsConsts canonName cnm cv }
        return { st with sym := s, flatDecls := st.flatDecls ++ [.classDecl flatCd] }
    | .fnDecl fd => do
      let isExtC := inExternC || fd.isExternC
      let nsKey := manglePath curNs
      let st ← get
      let activeU := st.sym.activeUsings curNs
      -- Out-of-line member function: resolve class path and defer to PR-CPP-2 `ClassRaii`
      if let some qc := fd.qualClass then
        let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
        let clsCanon ← match clsOpt with
          | some c => pure c
          | none =>
            let qStr := String.intercalate "::" qc
            throw s!"unknown class '{qStr}' in out-of-line method '{fd.name}'"
        let (clsNs, clsU) := outOfLineClassScope st.sym curNs activeU clsCanon
        let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU fd.retTy)
        let params ← fd.params.mapM fun p => do
          let pty ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU p.ty)
          pure { p with ty := pty }
        let fd' := { fd with qualClass := some [clsCanon], retTy, params }
        modify fun st => { st with flatDecls := st.flatDecls ++ [.fnDecl fd'] }
        return
      -- Free function (allow plain `auto` return type when body is present for Pass 1b.5 deduction)
      let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU fd.retTy)
      if retTy.hasAuto && !(retTy.ty == .auto && !retTy.isConst && fd.body.isSome && !isExtC) then
        throw s!"C++0 does not allow 'auto' in return type of '{fd.name}'"
      let params ← fd.params.mapM fun p => do
        let pty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU p.ty)
        if pty.hasAuto then
          throw s!"C++0 does not allow 'auto' in parameter type of '{fd.name}'"
        pure { p with ty := pty }
      if isExtC then
        MonadExcept.ofExcept (checkExternCType fd.name retTy)
        for p in params do
          MonadExcept.ofExcept (checkExternCType fd.name p.ty)
      let stem := if isExtC then fd.name else manglePath (curNs ++ [fd.name])
      if !isExtC then
        checkUniqueOrigin false stem (curNs ++ [fd.name])
      let existing := st.sym.fnOverloads.getD stem []
      let sameIdx? := existing.findIdx? fun prev => paramSigsEqual prev.params params
      if isExtC then
        if sameIdx?.isNone && !existing.isEmpty then
          throw s!"extern \"C\" function '{fd.name}' cannot be overloaded"
      else if st.sym.externCNames.contains stem then
        if sameIdx?.isNone && !existing.isEmpty then
          throw s!"cannot overload extern \"C\" function '{fd.name}'"
      let fd' : FnDecl := {
        fd with name := stem, isExternC := isExtC, retTy, params
      }
      let newInfo : FnInfo := {
        mangledName := stem, stem, nsPath := curNs, rawName := fd.name
        retTy, params, isExternC := isExtC, isStatic := fd.isStatic
        isInline := fd.isInline, isConstexpr := fd.isConstexpr
        isDeleted := fd.isDeleted, hasDef := fd.body.isSome
      }
      let updatedList := match sameIdx? with
        | some idx =>
          existing.set idx { newInfo with hasDef := existing[idx]!.hasDef || fd.body.isSome }
        | none => existing ++ [newInfo]
      modify fun st =>
        let sym1 := {
          st.sym with
          fnOverloads := st.sym.fnOverloads.insert stem updatedList
          nsFns :=
            let m1 := addNsEntry st.sym.nsFns nsKey fd.name stem
            if isExtC then addNsEntry m1 "" fd.name stem else m1
          externCNames := if isExtC then st.sym.externCNames.insert stem else st.sym.externCNames
          fnEnclosingNs := st.sym.fnEnclosingNs.insert stem curNs
          fnScopeUsings := st.sym.fnScopeUsings.insert stem activeU
        }
        { st with sym := sym1, flatDecls := st.flatDecls ++ [.fnDecl fd'] }
    | .operatorDecl od => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      if od.op == .call then
        if od.isStatic then
          throw "member operator() cannot be declared 'static'"
        let some qc := od.qualClass
          | throw "operator() must be declared as a non-static member function"
        let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
        let clsCanon ← match clsOpt with
          | some c => pure c
          | none =>
            throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line operator()"
        let (clsNs, clsU) := outOfLineClassScope st.sym curNs activeU clsCanon
        let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU od.retTy)
        let params ← od.params.mapM fun p => do
          let pty ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU p.ty)
          pure { p with ty := pty }
        let fd' : FnDecl := {
          name := "__op_call", qualClass := some [clsCanon], isStatic := false
          isInline := od.isInline, inlineAttr := od.inlineAttr, isConstMethod := od.isConst
          retTy, params, body := od.body
        }
        modify fun st => { st with flatDecls := st.flatDecls ++ [.fnDecl fd'] }
        return
      let (opNs, opU, odQc) ← match od.qualClass with
        | some qc =>
          let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
          let clsCanon ← match clsOpt with
            | some c => pure c
            | none =>
              throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line operator"
          let (cn, cu) := outOfLineClassScope st.sym curNs activeU clsCanon
          pure (cn, cu, some [clsCanon])
        | none => pure (curNs, activeU, none)
      let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym opNs opU od.retTy)
      let params ← od.params.mapM fun p => do
        pure { p with ty := ← MonadExcept.ofExcept (resolveTypeInScope st.sym opNs opU p.ty) }
      let od' := { od with qualClass := odQc, retTy, params }
      modify fun st => { st with flatDecls := st.flatDecls ++ [.operatorDecl od'] }
    | .outOfLineCtor qc ctor => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
      let clsCanon ← match clsOpt with
        | some c => pure c
        | none => throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line constructor"
      let (clsNs, clsU) := outOfLineClassScope st.sym curNs activeU clsCanon
      let params ← ctor.params.mapM fun p => do
        pure { p with ty := ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU p.ty) }
      modify fun st =>
        { st with
          sym := { st.sym with outOfLineCtors := st.sym.outOfLineCtors.insert clsCanon }
          flatDecls := st.flatDecls ++ [.outOfLineCtor [clsCanon] { ctor with params }] }
    | .outOfLineDtor qc dtor => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
      let clsCanon ← match clsOpt with
        | some c => pure c
        | none => throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line destructor"
      modify fun st =>
        { st with
          sym := { st.sym with outOfLineDtors := st.sym.outOfLineDtors.insert clsCanon }
          flatDecls := st.flatDecls ++ [.outOfLineDtor [clsCanon] dtor] }
    | .outOfLineAssignOp qc aop => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
      let clsCanon ← match clsOpt with
        | some c => pure c
        | none => throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line operator="
      let (clsNs, clsU) := outOfLineClassScope st.sym curNs activeU clsCanon
      let rRet ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU aop.retTy)
      let rParamTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym clsNs clsU aop.param.ty)
      let aop' := { aop with retTy := rRet, param := { aop.param with ty := rParamTy } }
      modify fun st =>
        { st with flatDecls := st.flatDecls ++ [.outOfLineAssignOp [clsCanon] aop'] }
    | .constTable td => collectConstTableDecl curNs td
    | .templateClassDecl _ _ _ | .templateFnDecl _ _ _ | .templateAliasDecl _ _ _
    | .templateOperatorDecl _ _ _ | .templateOutOfLineCtor _ _ _ _
    | .templateOutOfLineDtor _ _ _ _ | .templateOutOfLineAssignOp _ _ _ _
    | .templateExplicitInst _ _ _ _ =>
      throw ("internal error: uninstantiated template declaration reached Pass 1 " ++
        "(requires Pass 0.6 template monomorphizer)")

private def collectDecls (curNs : List String) (inExternC : Bool)
    (decls : List CppDecl) : CollectM Unit := do
  for d in decls do
    collectOne curNs inExternC d

/-- Finalize mangled names across all collected free function overload sets, deduplicating
redundant forward declarations superseded by a same-TU definition. -/
private def finalizeFunctionMangling (st : CollectState)
    (forcedOverloadedStems : Std.HashSet String := {}) : Except String CollectState := do
  let mut newOverloads : Std.HashMap String (List FnInfo) := {}
  let mut byMangled : Std.HashMap String FnInfo := {}
  let mut fnNs := st.sym.fnEnclosingNs
  let mut fnUs := st.sym.fnScopeUsings
  for (stem, ovs) in st.sym.fnOverloads.toList do
    let isOv := ovs.length > 1 || forcedOverloadedStems.contains stem
    let mut updated : List FnInfo := []
    for info in ovs do
      let ps := info.params.map (·.ty)
      let baseM := mangleFnName stem ps isOv info.isExternC
      let mName ←
        if !byMangled.contains baseM then pure baseM
        else if isOv then
          let injM := s!"{stem}__inj_{String.intercalate "_" (ps.map mangleTypeInj)}"
          if !byMangled.contains injM then pure injM
          else throw s!"C++0 mangled function name collision at '{injM}'"
        else throw s!"C++0 mangled function name collision at '{baseM}'"
      let info' := { info with mangledName := mName }
      updated := updated ++ [info']
      byMangled := byMangled.insert mName info'
      if let some ns := st.sym.fnEnclosingNs.get? stem then
        fnNs := fnNs.insert mName ns
      if let some us := st.sym.fnScopeUsings.get? stem then
        fnUs := fnUs.insert mName us
    newOverloads := newOverloads.insert stem updated
  let renamedDecls : List CppDecl := st.flatDecls.map fun d =>
    match d with
    | .fnDecl fd =>
      if fd.qualClass.isSome then d
      else
        let ovs := newOverloads.getD fd.name []
        let isOv := ovs.length > 1 || forcedOverloadedStems.contains fd.name
        let mName := match ovs.find? (fun inf => paramSigsEqual inf.params fd.params) with
          | some inf => inf.mangledName
          | none =>
            mangleFnName fd.name (fd.params.map (·.ty)) isOv fd.isExternC
        .fnDecl { fd with name := mName }
    | other => other
  let mut hasDefSet : Std.HashSet String := {}
  let mut fwdAttrs : Std.HashMap String (Bool × CppInlineAttr) := {}
  let mut seenRet : Std.HashMap String QualType := {}
  for d in renamedDecls do
    if let .fnDecl fd := d then
      if fd.qualClass.isNone then
        if let some prevRet := seenRet.get? fd.name then
          if prevRet.ty != fd.retTy.ty || prevRet.isRef != fd.retTy.isRef then
            throw s!"conflicting return types for function '{fd.name}'"
        else
          seenRet := seenRet.insert fd.name fd.retTy
        if fd.body.isSome then
          hasDefSet := hasDefSet.insert fd.name
        else
          let (prevInl, prevAttr) := fwdAttrs.getD fd.name (false, CppInlineAttr.auto)
          let mergedAttr ←
            if prevAttr == .auto then pure fd.inlineAttr
            else if fd.inlineAttr == .auto || prevAttr == fd.inlineAttr then pure prevAttr
            else throw s!"conflicting inline attributes for '{fd.name}'"
          fwdAttrs := fwdAttrs.insert fd.name (prevInl || fd.isInline, mergedAttr)
  let mut seenFwd : Std.HashSet String := {}
  let mut flatDecls' : List CppDecl := []
  for d in renamedDecls do
    match d with
    | .fnDecl fd =>
      if fd.qualClass.isNone && fd.body.isNone then
        if hasDefSet.contains fd.name || seenFwd.contains fd.name then
          pure ()
        else
          seenFwd := seenFwd.insert fd.name
          let (inl, attr) := fwdAttrs.getD fd.name (fd.isInline, fd.inlineAttr)
          flatDecls' := flatDecls' ++ [.fnDecl { fd with isInline := inl, inlineAttr := attr }]
      else if fd.qualClass.isNone && fd.body.isSome then
        let (fwdInl, fwdAttr) := fwdAttrs.getD fd.name (false, CppInlineAttr.auto)
        let mergedAttr ←
          if fwdAttr == .auto then pure fd.inlineAttr
          else if fd.inlineAttr == .auto || fwdAttr == fd.inlineAttr then pure fwdAttr
          else throw s!"conflicting inline attributes for '{fd.name}'"
        flatDecls' := flatDecls' ++
          [.fnDecl { fd with isInline := fd.isInline || fwdInl, inlineAttr := mergedAttr }]
      else
        flatDecls' := flatDecls' ++ [d]
    | other => flatDecls' := flatDecls' ++ [other]
  pure {
    sym := {
      st.sym with
      fnOverloads := newOverloads
      fnByMangled := byMangled
      fnEnclosingNs := fnNs
      fnScopeUsings := fnUs
    }
    flatDecls := flatDecls'
  }

/-- Collect resolved pre-mangling free-function overloads for cross-TU overload unification. -/
public def collectPreMangleOverloads (unit : CppUnit) :
    Except String (Std.HashMap String (List FnInfo)) := do
  let hasObj := declsHaveObjFeatures unit.decls
  let (_, st) ← (collectDecls [] false unit.decls).run { deferAsserts := hasObj }
  pure st.sym.fnOverloads

/-- Evaluate any `static_assert`s deferred until after `Hierarchy` layout & `VTAG` injection. -/
public def evalDeferredStaticAsserts (sym : SymbolTable) : Except String SymbolTable := do
  for (ns, us, c, msg) in sym.deferredStaticAsserts do
    let v ← evalCppConstInt sym ns us {} c
    if v == 0 then
      throw s!"static assertion failed: \"{msg}\""
  pure { sym with deferredStaticAsserts := [] }

/-- Pass 1 entry point: flatten namespaces, resolve `using`/aliases/`enum class`/`constexpr`,
validate `extern "C"`, compute SysV LP64 struct layouts, and build the shared `SymbolTable`. -/
public def resolveNamespacesAndCollect (unit : CppUnit)
    (forcedOverloadedStems : Std.HashSet String := {})
    (realFnPtr : Bool := true) : Except String (CppUnit × SymbolTable) := do
  let hasObj := declsHaveObjFeatures unit.decls
  let (_, st) ← (collectDecls [] false unit.decls).run
    { deferAsserts := hasObj, sym := { realFnPtr } }
  let st' ← finalizeFunctionMangling st forcedOverloadedStems
  pure ({ decls := st'.flatDecls }, st'.sym)

end LeanQbe.T.Frontend.C0.Cpp
