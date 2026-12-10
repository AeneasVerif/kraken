/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import Std.Data.HashMap
public import Std.Data.HashSet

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

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-! ## Deterministic Mangling Helpers -/

/-- Canonical namespace-qualified stem (`["a", "b", "f"]` -> `"a__b__f"`). -/
def manglePath (path : List String) : String :=
  String.intercalate "__" path

private def mangleInjAtom (s : String) : String :=
  s!"{s.length}_{s}"

/-- Length-prefixed injective type tag used when unprefixed mangling collides. -/
partial def mangleTypeInj (qt : QualType) : String :=
  match qt.ty with
  | .void => "v"
  | .bool => "b"
  | .int false w => s!"u{w}"
  | .int true w => s!"i{w}"
  | .f64 => "f64"
  | .ptr e => if e.isConst then s!"cp_{mangleTypeInj e}" else s!"p_{mangleTypeInj e}"
  | .ref e => if e.isConst then s!"cr_{mangleTypeInj e}" else s!"r_{mangleTypeInj e}"
  | .rvalRef e => if e.isConst then s!"crr_{mangleTypeInj e}" else s!"rr_{mangleTypeInj e}"
  | .array e len? => s!"arr_{len?.getD 0}_{mangleTypeInj e}"
  | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ =>
    let ps := p.map mangleInjAtom
    s!"s{p.length}_{String.intercalate "_" ps}"
  | .anonAggregate _ _ => "anon"
  | .tuple ts => s!"tup{ts.length}_{String.intercalate "_" (ts.map mangleTypeInj)}"
  | .optional e => s!"opt_{mangleTypeInj e}"
  | .expected ok err => s!"exp_{mangleTypeInj ok}_{mangleTypeInj err}"
  | .span e => s!"sp_{mangleTypeInj e}"
  | .uniquePtr e => s!"uptr_{mangleTypeInj e}"
  | .boringArray e => s!"barr_{mangleTypeInj e}"
  | .inplaceVector e cap => s!"ivec_{cap}_{mangleTypeInj e}"
  | .fnPtr ret ps =>
    let psTag := if ps.isEmpty then "" else "_" ++ String.intercalate "_" (ps.map mangleTypeInj)
    s!"fp{ps.length}_{mangleTypeInj ret}{psTag}"
  | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ => "tmpl"
  | .auto => "auto"
  | .nullptrTy => "np"

/-- Prefix-free injective type tag used when mangling overloaded functions/methods. -/
partial def mangleType (qt : QualType) : String :=
  match qt.ty with
  | .void => "v"
  | .bool => "b"
  | .int false w => s!"u{w}"
  | .int true w => s!"i{w}"
  | .f64 => "f64"
  | .ptr e => if e.isConst then s!"cp_{mangleType e}" else s!"p_{mangleType e}"
  | .ref e => if e.isConst then s!"cr_{mangleType e}" else s!"r_{mangleType e}"
  | .rvalRef e => if e.isConst then s!"crr_{mangleType e}" else s!"rr_{mangleType e}"
  | .array e len? => s!"arr_{len?.getD 0}_{mangleType e}"
  | .named p _ | .structTag p _ | .unionTag p _ | .enumTag p _ => s!"s_{manglePath p}"
  | .anonAggregate _ _ => "anon"
  | .tuple ts => s!"tup_{ts.length}_{String.intercalate "_" (ts.map mangleType)}"
  | .optional e => s!"opt_{mangleType e}"
  | .expected ok err => s!"exp_{mangleType ok}_{mangleType err}"
  | .span e => s!"sp_{mangleType e}"
  | .uniquePtr e => s!"uptr_{mangleType e}"
  | .boringArray e => s!"barr_{mangleType e}"
  | .inplaceVector e cap => s!"ivec_{cap}_{mangleType e}"
  | .fnPtr ret ps =>
    let psTag := if ps.isEmpty then "" else "_" ++ String.intercalate "_" (ps.map mangleType)
    s!"fp_{ps.length}_{mangleType ret}{psTag}"
  | .templateApp _ _ _ _ | .arrayExpr _ _ | .inplaceVectorExpr _ _ => "tmpl"
  | .auto => "auto"
  | .nullptrTy => "np"

/-- Mangled suffix for overloadable operators (used by PR-CPP-3). -/
def mangleOpName : OverloadOp → String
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
  | .convBool => "op_bool"

/-- Compute final emitted C0 function name (`extern "C"` stays unmangled; non-overloaded
functions keep clean `stem`; overloaded sets append prefix-free parameter type tags). -/
def mangleFnName (stem : String) (paramTys : List QualType)
    (isOverloaded : Bool) (isExternC : Bool) : String :=
  if isExternC || !isOverloaded then stem
  else if paramTys.isEmpty then s!"{stem}__void"
  else s!"{stem}__{String.intercalate "_" (paramTys.map mangleType)}"

/-! ## Shared Symbol Table Structures -/

/-- Storage/ABI classification for classes and structs. -/
inductive ClassKind : Type
  | regHandle (byteSize : Nat)
  | sroa (scalarFields : List (String × QualType))
  | memOnly
  deriving Repr, BEq, Inhabited

/-- Resolved field metadata on a `ClassInfo`. -/
structure FieldInfo : Type where
  name : String
  ty : QualType
  bitWidth : Option Nat := none
  access : Access := .public_
  deriving Repr, BEq, Inhabited

/-- Resolved member function metadata (populated by PR-CPP-2 `ClassRaii` & Tier-2 `Obj`). -/
structure MethodInfo : Type where
  mangledName : String
  className : String
  methodName : String
  retTy : QualType
  params : List ParamDecl
  access : Access := .public_
  isConst : Bool := false
  isStatic : Bool := false
  isInline : Bool := false
  hasMutableReinterpret : Bool := false
  isVirtual : Bool := false
  isOverride : Bool := false
  isFinal : Bool := false
  isPureVirtual : Bool := false
  hasBody : Bool := true
  vtableRoot : Option String := none
  vtableName : Option String := none
  deriving Repr, BEq, Inhabited

/-- Resolved constructor metadata (populated by PR-CPP-2 `ClassRaii`). -/
structure CtorInfo : Type where
  mangledName : String
  className : String
  params : List ParamDecl
  access : Access := .public_
  isExplicit : Bool := false
  isDeleted : Bool := false
  deriving Repr, BEq, Inhabited

/-- Resolved class/struct/union metadata shared across all C++0 passes. -/
structure ClassInfo : Type where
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
  isMoveOnly : Bool := false
  hasDeletedCopyAssign : Bool := false
  dtorMangledName : Option String := none
  methods : Std.HashMap String (List MethodInfo) := {}
  operators : List (OverloadOp × MethodInfo) := []
  consts : Std.HashMap String (QualType × Int) := {}
  typeAliases : Std.HashMap String QualType := {}
  isLambdaClosure : Bool := false
  friendOfClass : Option String := none
  deriving Inhabited

/-- Resolved `enum` / `enum class` metadata. -/
structure EnumInfo : Type where
  canonName : String
  isScoped : Bool
  baseTy : QualType
  items : Std.HashMap String Int := {}
  deriving Inhabited

/-- Resolved free function metadata. -/
structure FnInfo : Type where
  mangledName : String
  stem : String
  nsPath : List String := []
  rawName : String := ""
  retTy : QualType
  params : List ParamDecl
  isExternC : Bool := false
  isStatic : Bool := false
  isInline : Bool := false
  isConstexpr : Bool := false
  isDeleted : Bool := false
  hasDef : Bool := false
  hasMutableReinterpret : Bool := false
  deriving Repr, BEq, Inhabited

/-- Active `using` directives in a namespace or lexical block. -/
structure ScopeUsings : Type where
  usingNamespaces : List (List String) := []
  symbolImports : Std.HashMap String (List String) := {}
  typeAliases : Std.HashMap String QualType := {}
  deriving Inhabited

/-- Unified symbol table shared by PR-CPP-1, PR-CPP-2, PR-CPP-3, and PR-CPP-4. -/
structure SymbolTable : Type where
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
  deriving Inhabited

/-! ## Inheritance, Member Access & Shared Type Compatibility Helpers -/

/-- Whether `subCanon` is `baseCanon` or a transitive derived subclass of `baseCanon`. -/
def isDerivedFrom (sym : SymbolTable) (subCanon baseCanon : String) : Bool :=
  subCanon == baseCanon ||
    ((sym.classes.get? subCanon).map (fun ci => ci.ancestors.contains baseCanon) |>.getD false)

/-- Whether `subCanon` is a strict subclass of `baseCanon` (`subCanon != baseCanon`). -/
def isStrictDerivedOf (sym : SymbolTable) (subCanon baseCanon : String) : Bool :=
  subCanon != baseCanon && isDerivedFrom sym subCanon baseCanon

/-- Number of `.__base` hops from `subCanon` up to `baseCanon` (`0` if equal). -/
def baseChainDepth (sym : SymbolTable) (subCanon baseCanon : String) : Option Nat :=
  if subCanon == baseCanon then some 0
  else
    match sym.classes.get? subCanon with
    | some ci => (ci.ancestors.findIdx? (· == baseCanon)).map (· + 1)
    | none => none

/-- Lowest common base class of `cls1` and `cls2` in the single-inheritance forest, if any. -/
def commonAncestor? (sym : SymbolTable) (cls1 cls2 : String) : Option String :=
  if isDerivedFrom sym cls2 cls1 then some cls1
  else if isDerivedFrom sym cls1 cls2 then some cls2
  else
    match sym.classes.get? cls1 with
    | some ci1 => ci1.ancestors.find? fun a => isDerivedFrom sym cls2 a
    | none => none

/-- Check whether `enclosingCls?` (or the enclosing class of a synthesized `[this]` lambda closure)
has private member access to `declCls`. -/
def hasClassAccess (sym : SymbolTable) (enclosingCls? : Option String) (declCls : String) : Bool :=
  match enclosingCls? with
  | none => false
  | some enc =>
    enc == declCls || ((sym.classes.get? enc).bind (·.friendOfClass) == some declCls)

/-- Enforce `public:` / `protected:` / `private:` member access from `enclosingCls?`. -/
def checkMemberAccess (sym : SymbolTable) (enclosingCls? : Option String) (declCls : String)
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
def cppClassOfType? (sym : SymbolTable) (t : CppType) : Option String :=
  match t with
  | .structTag [nm] _ | .unionTag [nm] _ | .named [nm] _ =>
    if sym.classes.contains nm then some nm else none
  | _ => none

/-- Resolve a direct or inherited field `fld` on `aggTy`, returning `(fi, baseDepth)`. -/
def lookupClassFieldChain (sym : SymbolTable) (enclosingCls? : Option String)
    (aggTy : CppType) (fld : String) : Except String (FieldInfo × Nat) := do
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

def projectBaseExpr (base : CppExpr) (depth : Nat) (fld : String) (isArrow : Bool) : CppExpr :=
  if isArrow then
    if depth == 0 then .arrow base fld
    else
      let b0 := CppExpr.arrow base "__base"
      let bk := (List.range (depth - 1)).foldl (fun acc _ => .field acc "__base") b0
      .field bk fld
  else
    let bk := (List.range depth).foldl (fun acc _ => .field acc "__base") base
    .field bk fld

def projectBaseLVal (base : CppLVal) (depth : Nat) (fld : String) : CppLVal :=
  let bk := (List.range depth).foldl (fun acc _ => .dot acc "__base") base
  .dot bk fld

def projectArrowBaseLVal (ptr : CppExpr) (depth : Nat) (fld : String) : CppLVal :=
  if depth == 0 then .arrow ptr fld
  else
    let b0 := CppLVal.arrow ptr "__base"
    let bk := (List.range (depth - 1)).foldl (fun acc _ => .dot acc "__base") b0
    .dot bk fld

partial def resolvedExprToLVal? : CppExpr → Option CppLVal
  | .var nm => some (.var nm)
  | .unary .deref p => some (.deref p)
  | .arrow p fld => some (.arrow p fld)
  | .index a i => some (.index a i)
  | .field b fld =>
    match resolvedExprToLVal? b with
    | some lv => some (.dot lv fld)
    | none => some (.exprDot b fld)
  | _ => none

def cppTypeOfC0Int : C0Type → CppType
  | .bool => .bool
  | .int s w => .int s w
  | .f64 => .f64
  | _ => CppType.i32

def isArithCppTy : CppType → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

def isIntCppTy : CppType → Bool
  | .bool | .int _ _ => true
  | _ => false

def scopedEnumInfo? (sym : SymbolTable) : CppType → Option EnumInfo
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then some ei else none
    | none => none
  | _ => none

def unwrapUnscopedEnum (sym : SymbolTable) (t : CppType) : CppType :=
  match t with
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => if ei.isScoped then t else ei.baseTy.ty
    | none => t
  | _ => t

def intPromoteExact : CppType → CppType
  | .bool => CppType.i32
  | .int s w => if w < 32 then CppType.i32 else .int s w
  | t => t

def usualArithCpp (t1 t2 : CppType) : Except String CppType := do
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
def checkPtrConstCompat (srcInner tgtInner : QualType) (ctxDesc : String) :
    Except String Unit :=
  checkPtrConstCompatAux 0 true srcInner tgtInner ctxDesc

partial def stripNestedPtrConst (sym : SymbolTable) : CppType → CppType
  | .ptr inner => .ptr { ty := stripNestedPtrConst sym inner.ty, isConst := false }
  | t => unwrapUnscopedEnum sym t

def c0BuiltinRetTy? : String → Option QualType
  | "c0_rotl32" | "c0_rotr32" | "c0_clz32" | "c0_ctz32" | "c0_popcnt32" =>
    some (QualType.plain CppType.u32)
  | "c0_rotl64" | "c0_rotr64" | "c0_clz64" | "c0_ctz64" | "c0_popcnt64"
  | "c0_f64_to_bits" | "c0_f64_to_u64_sat" => some (QualType.plain CppType.u64)
  | "c0_bits_to_f64" => some (QualType.plain .f64)
  | "c0_prefetch0" | "c0_prefetch1" => some (QualType.plain .void)
  | _ => none

/-! ## Function-Pointer Sentinels & Signature Compatibility Helpers -/

def fnNullSentinelName : String := "__cpp0_fnnull__"
def fnRefSentinelPfx : String := "__cpp0_fnref__:"
def fnCallSentinelPfx : String := "__cpp0_fncall__:"
def fnOvSetTag : String := "__cpp0_ov_fnset"
def methodOvSetTag : String := "__cpp0_ov_methset"

def normFnPtrParamTy (qt : QualType) : QualType :=
  match qt.ty with
  | .array elem _ => QualType.plain (.ptr elem)
  | _ => if qt.isAnyRef then qt else { qt with isConst := false }

def normFnPtrRetTy (qt : QualType) : QualType :=
  if qt.isAnyRef then qt else { qt with isConst := false }

def fnPtrSigKey (retTy : QualType) (paramTys : List QualType) : String :=
  let nRet := normFnPtrRetTy retTy
  let nPs := paramTys.map normFnPtrParamTy
  let psTag := if nPs.isEmpty then "" else "_" ++ String.intercalate "_" (nPs.map mangleTypeInj)
  s!"{mangleTypeInj nRet}__{nPs.length}{psTag}"

def mkFnNullExpr : CppExpr :=
  .call [fnNullSentinelName] true []

def mkFnRefExpr (sigKey targetMangled : String) : CppExpr :=
  .call [s!"{fnRefSentinelPfx}{sigKey}:{targetMangled}"] true []

def mkFnCallExpr (sigKey : String) (callee : CppExpr) (args : List CppExpr) : CppExpr :=
  .call [s!"{fnCallSentinelPfx}{sigKey}"] true (callee :: args)

partial def fnPtrQualEq (sym : SymbolTable) (a b : QualType) : Bool :=
  let canonTag? (t : CppType) : Option String :=
    match t with
    | .structTag [nm] false | .unionTag [nm] false | .enumTag [nm] false => some nm
    | .named [nm] false =>
      if sym.classes.contains nm || sym.enums.contains nm then some nm else none
    | _ => none
  a.isConst == b.isConst &&
    (match canonTag? a.ty, canonTag? b.ty with
     | some na, some nb => na == nb
     | _, _ =>
       match a.ty, b.ty with
       | .ptr p1, .ptr p2 => fnPtrQualEq sym p1 p2
       | .ref r1, .ref r2 => fnPtrQualEq sym r1 r2
       | .rvalRef r1, .rvalRef r2 => fnPtrQualEq sym r1 r2
       | .array e1 l1, .array e2 l2 => l1 == l2 && fnPtrQualEq sym e1 e2
       | .tuple ts1, .tuple ts2 =>
         ts1.length == ts2.length && (ts1.zip ts2).all fun (x, y) => fnPtrQualEq sym x y
       | .optional e1, .optional e2 =>
         fnPtrQualEq sym { e1 with isConst := false } { e2 with isConst := false }
       | .expected o1 er1, .expected o2 er2 =>
         fnPtrQualEq sym { o1 with isConst := false } { o2 with isConst := false } &&
         fnPtrQualEq sym { er1 with isConst := false } { er2 with isConst := false }
       | .span e1, .span e2 => fnPtrQualEq sym e1 e2
       | .fnPtr rt1 ps1, .fnPtr rt2 ps2 =>
         fnPtrQualEq sym (normFnPtrRetTy rt1) (normFnPtrRetTy rt2) &&
         ps1.length == ps2.length &&
         (ps1.zip ps2).all fun (x, y) => fnPtrQualEq sym (normFnPtrParamTy x) (normFnPtrParamTy y)
       | t1, t2 => t1 == t2)

def fnPtrSigsMatch (sym : SymbolTable) (r1 : QualType) (ps1 : List QualType)
    (r2 : QualType) (ps2 : List QualType) : Bool :=
  fnPtrQualEq sym (normFnPtrRetTy r1) (normFnPtrRetTy r2) &&
  ps1.length == ps2.length &&
  (ps1.zip ps2).all fun (a, b) => fnPtrQualEq sym (normFnPtrParamTy a) (normFnPtrParamTy b)

/-! ## Scope & Using Helpers -/

/-- Return enclosing namespace prefixes from innermost `ns` out to global `[]`. -/
def enclosingNsPrefixes (ns : List String) : List (List String) := Id.run do
  let mut res : List (List String) := []
  let mut cur := ns
  for _ in [:ns.length] do
    res := res ++ [cur]
    cur := cur.dropLast
  return res ++ [[]]

/-- Merge two `ScopeUsings` (inner overrides outer on maps; namespaces unioned). -/
def ScopeUsings.merge (outer inner : ScopeUsings) : ScopeUsings := Id.run do
  let mut nsList := inner.usingNamespaces
  for p in outer.usingNamespaces do
    if !nsList.contains p then nsList := nsList ++ [p]
  let mut syms := outer.symbolImports
  for (k, v) in inner.symbolImports.toList do
    syms := syms.insert k v
  let mut aliases := outer.typeAliases
  for (k, v) in inner.typeAliases.toList do
    aliases := aliases.insert k v
  return { usingNamespaces := nsList, symbolImports := syms, typeAliases := aliases }

/-- Collect active `ScopeUsings` visible from namespace `curNs` (merging outer to inner). -/
def SymbolTable.activeUsings (sym : SymbolTable) (curNs : List String) : ScopeUsings :=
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

/-- Resolve a type name (qualified or unqualified) in scope `(curNs, usings)`. -/
def resolveNamedTypeInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option QualType) := do
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path (lookupDirectType sym))
  else
    let some nm := path.head? | return none
    if let some t := usings.typeAliases.get? nm then
      return some t
    if let some targetPath := usings.symbolImports.get? nm then
      if let some t := resolveQualifiedTarget [] true targetPath (lookupDirectType sym) then
        return some t
    for pfx in enclosingNsPrefixes curNs do
      if let some t := lookupDirectType sym pfx nm then
        return some t
    lookupUniqueInUsingNs "type" nm usings.usingNamespaces fun ns =>
      lookupDirectType sym ns nm

/-- Resolve all named types, aliases, and nested qualifiers inside `qt` in scope. -/
partial def resolveTypeInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (qt : QualType) (fuel : Nat := 64) : Except String QualType := do
  if fuel == 0 then
    throw s!"cyclic type alias while resolving {repr qt}"
  let mergeC (c1 : Bool) (t : QualType) : QualType := { t with isConst := c1 || t.isConst }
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
    if !isG && path.length == 1 && sym.classes.contains path.head! then
      let ci := sym.classes.get! path.head!
      let tag := if ci.isUnion then CppType.unionTag [ci.canonName] false
        else CppType.structTag [ci.canonName] false
      return { ty := tag, isConst := qt.isConst }
    if !isG && path.length == 1 && sym.enums.contains path.head! then
      return { ty := .enumTag path false, isConst := qt.isConst }
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved =>
      let merged := mergeC qt.isConst resolved
      if merged == qt then pure merged
      else resolveTypeInScope sym curNs usings merged (fuel - 1)
    | none =>
      throw s!"unknown type '{if isG then "::" else ""}{String.intercalate "::" path}'"
  | .structTag path isG =>
    if !isG && path.length == 1 && sym.classes.contains path.head! then
      return qt
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => pure (mergeC qt.isConst resolved)
    | none =>
      throw s!"unknown struct/class '{String.intercalate "::" path}'"
  | .unionTag path isG =>
    if !isG && path.length == 1 && sym.classes.contains path.head! then
      return qt
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => pure (mergeC qt.isConst resolved)
    | none =>
      throw s!"unknown union '{String.intercalate "::" path}'"
  | .enumTag path isG =>
    if !isG && path.length == 1 && sym.enums.contains path.head! then
      return qt
    match ← resolveNamedTypeInScope sym curNs usings path isG with
    | some resolved => pure (mergeC qt.isConst resolved)
    | none =>
      throw s!"unknown enum '{String.intercalate "::" path}'"

/-- Resolve a class/struct canonical name in scope. -/
def resolveClassInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option String) := do
  let lookup (ns : List String) (nm : String) : Option String :=
    (sym.nsClasses.get? (manglePath ns)).bind (·.get? nm)
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path lookup)
  else
    let some nm := path.head? | return none
    if let some targetPath := usings.symbolImports.get? nm then
      if let some c := resolveQualifiedTarget [] true targetPath lookup then
        return some c
    for pfx in enclosingNsPrefixes curNs do
      if let some c := lookup pfx nm then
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
    if let some targetPath := usings.symbolImports.get? nm then
      if let some e := resolveQualifiedTarget [] true targetPath lookup then
        return some e
    for pfx in enclosingNsPrefixes curNs do
      if let some e := lookup pfx nm then
        return some e
    lookupUniqueInUsingNs "enum" nm usings.usingNamespaces fun ns => lookup ns nm

/-- Resolve a compile-time constant (`EnumClass::Item`, `Cls::CONST`, `ns::CONST`, or
unqualified `CONST` via enclosing namespaces + `using`). -/
def resolveConstInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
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
    if let some targetPath := usings.symbolImports.get? nm then
      if let some cv := resolveQualifiedTarget [] true targetPath lookupNsConst then
        return some cv
    for pfx in enclosingNsPrefixes curNs do
      if let some cv := lookupNsConst pfx nm then
        return some cv
    lookupUniqueInUsingNs "constant" nm usings.usingNamespaces fun ns => lookupNsConst ns nm

/-- Resolve a free function stem (or unmangled `extern "C"` name) in scope. -/
def resolveFnStemInScope (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (path : List String) (isGlobal : Bool) : Except String (Option String) := do
  let lookup (ns : List String) (nm : String) : Option String :=
    (sym.nsFns.get? (manglePath ns)).bind (·.get? nm)
  if isGlobal || path.length > 1 then
    pure (resolveQualifiedTarget curNs isGlobal path lookup)
  else
    let some nm := path.head? | return none
    if let some targetPath := usings.symbolImports.get? nm then
      if let some f := resolveQualifiedTarget [] true targetPath lookup then
        return some f
    for pfx in enclosingNsPrefixes curNs do
      if let some f := lookup pfx nm then
        return some f
    lookupUniqueInUsingNs "function" nm usings.usingNamespaces fun ns => lookup ns nm

/-! ## Preliminary C0 Layout Environment & Compile-Time Constant Evaluation -/

/-- Convert a resolved `QualType` to raw `C0Type` for layout computation (`sizeof`/`offsetof`). -/
partial def qualTypeToLayoutC0Type (sym : SymbolTable) (qt : QualType) : Except String C0Type := do
  match qt.ty with
  | .void => pure .void
  | .bool => pure .bool
  | .int s w => pure (.int s w)
  | .f64 => pure .f64
  | .ptr e => pure (.ptr (← qualTypeToLayoutC0Type sym e))
  | .ref e => pure (.ptr (← qualTypeToLayoutC0Type sym e))
  | .rvalRef e => pure (.ptr (← qualTypeToLayoutC0Type sym e))
  | .array e len? => pure (.array (← qualTypeToLayoutC0Type sym e) len?)
  | .structTag [nm] _ | .named [nm] _ =>
    if let some ci := sym.classes.get? nm then
      pure (if ci.isUnion then .unionRef nm else .structRef nm)
    else if let some ei := sym.enums.get? nm then
      qualTypeToLayoutC0Type sym ei.baseTy
    else pure (.structRef nm)
  | .unionTag [nm] _ => pure (.unionRef nm)
  | .enumTag [nm] _ =>
    match sym.enums.get? nm with
    | some ei => qualTypeToLayoutC0Type sym ei.baseTy
    | none => pure .i32
  | .anonAggregate isU flds =>
    let c0Flds ← flds.mapM fun f => do
      pure { name := f.name, ty := ← qualTypeToLayoutC0Type sym f.ty, bitWidth := f.bitWidth }
    pure (.anonAggregate isU c0Flds)
  | .tuple ts => pure (.tuple (← ts.mapM (qualTypeToLayoutC0Type sym)))
  | .optional e =>
    let et ← qualTypeToLayoutC0Type sym e
    pure (.anonAggregate false [{ name := some "has_val", ty := .u8 },
      { name := some "val", ty := et }])
  | .expected ok err =>
    let ot ← qualTypeToLayoutC0Type sym ok
    let et ← qualTypeToLayoutC0Type sym err
    if ot == .void then
      pure (.anonAggregate false [{ name := some "ok", ty := .u8 },
        { name := some "err", ty := et }])
    else
      pure (.anonAggregate false [{ name := some "ok", ty := .u8 },
        { name := some "val", ty := ot }, { name := some "err", ty := et }])
  | .span e =>
    let et ← qualTypeToLayoutC0Type sym e
    pure (.anonAggregate false [{ name := some "data", ty := .ptr et },
      { name := some "len", ty := .u64 }])
  | .uniquePtr e =>
    let et ← qualTypeToLayoutC0Type sym e
    pure (.anonAggregate false [{ name := some "m_ptr", ty := .ptr et },
      { name := some "m_heap", ty := .ptr .void }])
  | .boringArray e =>
    let et ← qualTypeToLayoutC0Type sym e
    pure (.anonAggregate false [{ name := some "m_data", ty := .ptr et },
      { name := some "m_size", ty := .u64 },
      { name := some "m_heap", ty := .ptr .void }])
  | .inplaceVector e cap =>
    let et ← qualTypeToLayoutC0Type sym e
    let n := if cap == 0 then 1 else cap
    pure (.anonAggregate false [{ name := some "m_data", ty := .array et (some n) },
      { name := some "m_size", ty := .u64 }])
  | .fnPtr _ _ => pure .u32
  | other => throw s!"cannot compute C0 layout for type {repr other}"

/-- Build a `C0.LayoutEnv` from all structs/classes/unions registered so far in `sym`. -/
def buildCppLayoutEnv (sym : SymbolTable) : LayoutEnv := Id.run do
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

/-- Normalize integer constant `v` to match the width and signedness of C++ type `qt`. -/
partial def normalizeIntConstForTy (sym : SymbolTable) (qt : QualType) (v : Int) : Int :=
  match qt.ty with
  | .bool => if v != 0 then 1 else 0
  | .int isSigned w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then
      let m : Int := Int.ofNat (2 ^ w)
      let r := v % m
      let u := if r < 0 then r + m else r
      if !isSigned then u
      else
        let half : Int := Int.ofNat (2 ^ (w - 1))
        if u >= half then u - m else u
    else v
  | .ptr _ | .nullptrTy =>
    let m : Int := Int.ofNat (2 ^ 64)
    let r := v % m
    if r < 0 then r + m else r
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => normalizeIntConstForTy sym ei.baseTy v
    | none => v
  | _ => v

/-- Construct the C0-typed literal/cast expression for compile-time constant `val`. -/
partial def mkConstLiteralExpr (sym : SymbolTable) (cty : QualType) (val : Int) : CppExpr :=
  let nv := normalizeIntConstForTy sym cty val
  let rec fromBase : CppType → CppExpr
    | .bool => .boolLit (nv != 0)
    | .int false 64 => .intLit nv .ull true
    | .int true 64 => .intLit nv .ll true
    | .int false 32 => .intLit nv .u true
    | .int true 32 => .intLit nv .none true
    | .int s w =>
      if w == 8 || w == 16 then
        .cast (QualType.plain (.int s w)) (.intLit nv .none true)
      else .intLit nv .none true
    | .enumTag [nm] _ | .named [nm] _ =>
      match sym.enums.get? nm with
      | some ei => fromBase ei.baseTy.ty
      | none => .intLit nv .none true
    | _ => .intLit nv .none true
  fromBase cty.ty

/-- Convert `(qt, v)` into a typed C99/C++ `ConstInt` using `sym` enum underlying types. -/
partial def constIntOfQualType (sym : SymbolTable) (qt : QualType) (v : Int) : ConstInt :=
  match qt.ty with
  | .bool => constIntOfBool (v != 0)
  | .int s w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then constIntOfSignedBits s w v
    else constIntOfLit v .none true
  | .ptr _ | .nullptrTy => constIntOfSignedBits false 64 v
  | .enumTag [nm] _ | .named [nm] _ =>
    match sym.enums.get? nm with
    | some ei => constIntOfQualType sym ei.baseTy v
    | none => constIntOfLit v .none true
  | _ => constIntOfLit v .none true

/-- Convert a typed `ConstInt` back into a `QualType` (`bool` or `.int signed bits`). -/
def qualTypeOfConstInt (c : ConstInt) : QualType :=
  if c.isBool then QualType.plain .bool
  else QualType.plain (.int c.signed c.bits)

/-- Evaluate a C0/C++0 binary operator on compile-time `Int` values, using floor division
(`Int.fdiv`) for arithmetic right-shift of negative integers. -/
def evalCppConstBinOp (op : BinOp) (va vb : Int) : Except String Int :=
  if op == .shr then
    if vb < 0 || vb >= 64 then
      throw s!"shift count {vb} out of range [0, 64) in constant expression"
    else
      pure (Int.fdiv va ((2 : Int) ^ vb.toNat))
  else
    evalConstBinOp op va vb

/-- Check whether `s` contains a `continue` belonging to an enclosing loop (not nested loops). -/
partial def stmtHasUnnestedContinue : CppStmt → Bool
  | .continueStmt => true
  | .block ss => ss.any stmtHasUnnestedContinue
  | .ifStmt _ t e? => stmtHasUnnestedContinue t || (e?.any stmtHasUnnestedContinue)
  | .switchStmt _ arms => arms.any fun a => a.body.any stmtHasUnnestedContinue
  | .labelStmt _ inner => stmtHasUnnestedContinue inner
  | _ => false

/-- Rewrite unnested `continue` statements in `s` into `goto lbl` (preserving nested loops). -/
partial def rewriteUnnestedContinue (lbl : String) (s : CppStmt) : CppStmt :=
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
def buildHoistedDoWhileStmt {m : Type → Type} [Monad m] (freshTmp : String → m String)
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
partial def evalCppConstTyped (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (extraConsts : Std.HashMap String Int := {}) : CppExpr → Except String ConstInt
  | .intLit v suf isDec => pure (constIntOfLit v suf isDec)
  | .boolLit b => pure (constIntOfBool b)
  | .var nm =>
    if let some v := extraConsts.get? nm then pure (constIntOfLit v .none true)
    else do
      match ← resolveConstInScope sym curNs usings [nm] false with
      | some (cty, v) => pure (constIntOfQualType sym cty v)
      | none => throw s!"unknown constant '{nm}' in constant integer expression"
  | .qualVar path isG => do
    match ← resolveConstInScope sym curNs usings path isG with
    | some (cty, v) => pure (constIntOfQualType sym cty v)
    | none => throw s!"unknown constant '{String.intercalate "::" path}' in constant expression"
  | .cast ty e | .staticCast ty e | .reinterpretCast ty e => do
    let c ← evalCppConstTyped sym curNs usings extraConsts e
    let rty := (resolveTypeInScope sym curNs usings ty).toOption.getD ty
    pure (constIntOfQualType sym rty c.val)
  | .sizeofTy ty => do
    let rty ← resolveTypeInScope sym curNs usings ty
    let c0ty ← qualTypeToLayoutC0Type sym rty
    let (sz, _) ← typeSizeAlign (buildCppLayoutEnv sym) c0ty
    pure (constIntOfSignedBits false 64 (Int.ofNat sz))
  | .alignofTy ty => do
    let rty ← resolveTypeInScope sym curNs usings ty
    let c0ty ← qualTypeToLayoutC0Type sym rty
    let (_, al) ← typeSizeAlign (buildCppLayoutEnv sym) c0ty
    pure (constIntOfSignedBits false 64 (Int.ofNat al))
  | .sizeofExpr sub => do
    let tyOpt : Option QualType := match sub with
      | .boolLit _ => some (QualType.plain .bool)
      | .intLit v suf isDec =>
        match intLitType v suf isDec with
        | .int s w => some (QualType.plain (.int s w))
        | _ => some (QualType.plain CppType.i32)
      | .cast t _ | .staticCast t _ | .reinterpretCast t _ =>
        some ((resolveTypeInScope sym curNs usings t).toOption.getD t)
      | .var nm =>
        match resolveConstInScope sym curNs usings [nm] false with
        | .ok (some (cty, _)) => some cty
        | _ => match resolveFnStemInScope sym curNs usings [nm] false with
          | .ok (some canon) =>
            (sym.constTables.get? canon).map fun (et, n) =>
              QualType.mkConst (.array et (some n))
          | _ => none
      | .qualVar path isG =>
        match resolveConstInScope sym curNs usings path isG with
        | .ok (some (cty, _)) => some cty
        | _ => none
      | _ => none
    match tyOpt with
    | some qt =>
      let c0ty ← qualTypeToLayoutC0Type sym qt
      let (sz, _) ← typeSizeAlign (buildCppLayoutEnv sym) c0ty
      pure (constIntOfSignedBits false 64 (Int.ofNat sz))
    | none => throw s!"unsupported 'sizeof(expr)' in C++0 constant expression: {repr sub}"
  | .offsetof ty fld => do
    let rty ← resolveTypeInScope sym curNs usings ty
    let c0ty ← qualTypeToLayoutC0Type sym rty
    let lenv := buildCppLayoutEnv sym
    let mut resolvedOff? : Option Nat := (fieldByteOffset lenv c0ty fld).toOption
    if resolvedOff?.isNone then
      let mut pfx := "__base"
      for _ in [:16] do
        if let .ok off := fieldByteOffset lenv c0ty s!"{pfx}.{fld}" then
          resolvedOff? := some off
          break
        pfx := s!"{pfx}.__base"
    match resolvedOff? with
    | some off => pure (constIntOfSignedBits false 64 (Int.ofNat off))
    | none =>
      let off ← fieldByteOffset lenv c0ty fld
      pure (constIntOfSignedBits false 64 (Int.ofNat off))
  | .unary op e => do
    evalConstIntUnary op (← evalCppConstTyped sym curNs usings extraConsts e)
  | .binary .logand a b => do
    let va ← evalCppConstTyped sym curNs usings extraConsts a
    if va.val == 0 then pure (constIntOfBool false)
    else do
      let vb ← evalCppConstTyped sym curNs usings extraConsts b
      pure (constIntOfBool (vb.val != 0))
  | .binary .logor a b => do
    let va ← evalCppConstTyped sym curNs usings extraConsts a
    if va.val != 0 then pure (constIntOfBool true)
    else do
      let vb ← evalCppConstTyped sym curNs usings extraConsts b
      pure (constIntOfBool (vb.val != 0))
  | .binary op a b => do
    let ca ← evalCppConstTyped sym curNs usings extraConsts a
    let cb ← evalCppConstTyped sym curNs usings extraConsts b
    evalConstIntBinary op ca cb
  | .ternary c t e => do
    let vc ← evalCppConstTyped sym curNs usings extraConsts c
    let (chosen, other) := if vc.val != 0 then (t, e) else (e, t)
    let res ← evalCppConstTyped sym curNs usings extraConsts chosen
    match evalCppConstTyped sym curNs usings extraConsts other with
    | .ok otherRes =>
      if res.isBool && otherRes.isBool then pure res
      else
        let pr := res.promote
        let po := otherRes.promote
        let (cs, cw) := usualArithSignedBits pr.signed pr.bits po.signed po.bits
        pure (constIntOfSignedBits cs cw pr.val)
    | .error _ => pure res
  | other => throw s!"unsupported expression in C++0 constant integer expression: {repr other}"

/-- Evaluate a C++0 integer constant expression in scope `(curNs, usings)`. -/
partial def evalCppConstInt (sym : SymbolTable) (curNs : List String) (usings : ScopeUsings)
    (extraConsts : Std.HashMap String Int := {}) (e : CppExpr) : Except String Int := do
  pure (← evalCppConstTyped sym curNs usings extraConsts e).val

/-! ## `extern "C"` & Signature Validation -/

private partial def checkExternCType (fnName : String) (qt : QualType) : Except String Unit :=
  match qt.ty with
  | .ref _ | .rvalRef _ =>
    throw s!"extern \"C\" function '{fnName}' cannot use C++ reference type 'T&' in its signature"
  | .optional _ | .expected _ _ | .span _
  | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ =>
    throw s!"extern \"C\" function '{fnName}' cannot use C++ template type in its signature"
  | .auto =>
    throw s!"extern \"C\" function '{fnName}' cannot use 'auto' in its signature"
  | .ptr inner => checkExternCType fnName inner
  | .tuple ts => ts.forM (checkExternCType fnName)
  | _ => pure ()

private def inferConstexprAutoType (sym : SymbolTable) (curNs : List String)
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
  if !isUnion && (sizeBytes == 1 || sizeBytes == 2 || sizeBytes == 4 || sizeBytes == 8) then
    .regHandle sizeBytes
  else if !isUnion && !fields.isEmpty && fields.length ≤ 7 &&
      fields.all (fun f => f.bitWidth.isNone && isSimpleSroaScalar sym f.ty) then
    .sroa (fields.map fun f => (f.name, f.ty))
  else
    .memOnly

private def paramSigsEqual (a b : List ParamDecl) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (pa, pb) =>
    { pa.ty with isConst := false } == { pb.ty with isConst := false }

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

private def resolveNamespacePath (curNs : List String) (path : List String)
    (isGlobal : Bool) : List String :=
  if isGlobal then path else curNs ++ path

private partial def collectDecls (curNs : List String) (inExternC : Bool)
    (decls : List CppDecl) : CollectM Unit := do
  for d in decls do
    collectOne curNs inExternC d
where
  collectOne (curNs : List String) (inExternC : Bool) : CppDecl → CollectM Unit
    | .namespaceDecl path inner =>
      collectDecls (curNs ++ path) inExternC inner
    | .externCDecl inner =>
      collectDecls curNs true inner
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
        let fullPath := resolveNamespacePath (if isG then [] else curNs) path isG
        let resolvedPath :=
          if isG then path
          else
            let cand? := (enclosingNsPrefixes curNs).findSome? fun pfx =>
              let nsP := pfx ++ path.dropLast
              let k := manglePath nsP
              if ((st.sym.nsFns.get? k).bind (·.get? shortNm)).isSome ||
                 ((st.sym.nsClasses.get? k).bind (·.get? shortNm)).isSome ||
                 ((st.sym.nsEnums.get? k).bind (·.get? shortNm)).isSome ||
                 ((st.sym.nsTypes.get? k).bind (·.get? shortNm)).isSome ||
                 ((st.sym.nsConsts.get? k).bind (·.get? shortNm)).isSome then
                some (pfx ++ path)
              else none
            cand?.getD fullPath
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
            isInline := od.isInline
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
        let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU fd.retTy)
        let params ← fd.params.mapM fun p => do
          let pty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU p.ty)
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
        let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU od.retTy)
        let params ← od.params.mapM fun p => do
          let pty ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU p.ty)
          pure { p with ty := pty }
        let fd' : FnDecl := {
          name := "__op_call", qualClass := some [clsCanon], isStatic := false
          isInline := od.isInline, isConstMethod := od.isConst
          retTy, params, body := od.body
        }
        modify fun st => { st with flatDecls := st.flatDecls ++ [.fnDecl fd'] }
        return
      let retTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU od.retTy)
      let params ← od.params.mapM fun p => do
        pure { p with ty := ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU p.ty) }
      let od' := { od with retTy, params }
      modify fun st => { st with flatDecls := st.flatDecls ++ [.operatorDecl od'] }
    | .outOfLineCtor qc ctor => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
      let clsCanon ← match clsOpt with
        | some c => pure c
        | none => throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line constructor"
      let params ← ctor.params.mapM fun p => do
        pure { p with ty := ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU p.ty) }
      modify fun st =>
        { st with flatDecls := st.flatDecls ++ [.outOfLineCtor [clsCanon] { ctor with params }] }
    | .outOfLineDtor qc dtor => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
      let clsCanon ← match clsOpt with
        | some c => pure c
        | none => throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line destructor"
      modify fun st => { st with flatDecls := st.flatDecls ++ [.outOfLineDtor [clsCanon] dtor] }
    | .outOfLineAssignOp qc aop => do
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let clsOpt ← MonadExcept.ofExcept (resolveClassInScope st.sym curNs activeU qc false)
      let clsCanon ← match clsOpt with
        | some c => pure c
        | none => throw s!"unknown class '{String.intercalate "::" qc}' in out-of-line operator="
      let rRet ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU aop.retTy)
      let rParamTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU aop.param.ty)
      let aop' := { aop with retTy := rRet, param := { aop.param with ty := rParamTy } }
      modify fun st =>
        { st with flatDecls := st.flatDecls ++ [.outOfLineAssignOp [clsCanon] aop'] }
    | .constTable td => do
      let nsKey := manglePath curNs
      let st ← get
      let activeU := st.sym.activeUsings curNs
      let elemTy ← MonadExcept.ofExcept (resolveTypeInScope st.sym curNs activeU td.elemTy)
      let canon := manglePath (curNs ++ [td.name])
      checkUniqueOrigin false canon (curNs ++ [td.name])
      let tblLen := match td.strInit with
        | some s => s.length + 1
        | none => td.init.length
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
    | .templateClassDecl _ _ _ | .templateFnDecl _ _ _ | .templateAliasDecl _ _ _
    | .templateOperatorDecl _ _ _ | .templateOutOfLineCtor _ _ _ _
    | .templateOutOfLineDtor _ _ _ _ | .templateOutOfLineAssignOp _ _ _ _
    | .templateExplicitInst _ _ _ _ =>
      throw ("internal error: uninstantiated template declaration reached Pass 1 " ++
        "(requires Pass 0.6 template monomorphizer)")

/-- Finalize mangled names across all collected free function overload sets. -/
private def finalizeFunctionMangling (st : CollectState) : Except String CollectState := do
  let mut newOverloads : Std.HashMap String (List FnInfo) := {}
  let mut byMangled : Std.HashMap String FnInfo := {}
  let mut fnNs := st.sym.fnEnclosingNs
  let mut fnUs := st.sym.fnScopeUsings
  for (stem, ovs) in st.sym.fnOverloads.toList do
    let isOv := ovs.length > 1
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
  let flatDecls' := st.flatDecls.map fun d =>
    match d with
    | .fnDecl fd =>
      if fd.qualClass.isSome then d
      else
        let ovs := newOverloads.getD fd.name []
        let mName := match ovs.find? (fun inf => paramSigsEqual inf.params fd.params) with
          | some inf => inf.mangledName
          | none =>
            mangleFnName fd.name (fd.params.map (·.ty)) (ovs.length > 1) fd.isExternC
        .fnDecl { fd with name := mName }
    | other => other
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

/-- Evaluate any `static_assert`s deferred until after `Hierarchy` layout & `VTAG` injection. -/
def evalDeferredStaticAsserts (sym : SymbolTable) : Except String SymbolTable := do
  for (ns, us, c, msg) in sym.deferredStaticAsserts do
    let v ← evalCppConstInt sym ns us {} c
    if v == 0 then
      throw s!"static assertion failed: \"{msg}\""
  pure { sym with deferredStaticAsserts := [] }

/-- Pass 1 entry point: flatten namespaces, resolve `using`/aliases/`enum class`/`constexpr`,
validate `extern "C"`, compute SysV LP64 struct layouts, and build the shared `SymbolTable`. -/
def resolveNamespacesAndCollect (unit : CppUnit) : Except String (CppUnit × SymbolTable) := do
  let hasObj := declsHaveObjFeatures unit.decls
  let (_, st) ← (collectDecls [] false unit.decls).run { deferAsserts := hasObj }
  let st' ← finalizeFunctionMangling st
  pure ({ decls := st'.flatDecls }, st'.sym)

end LeanQbe.T.Frontend.C0.Cpp
