/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.Cpp.Syntax
public import LeanQbe.T.Frontend.C0.Cpp.Mangle

/-!
# 16-Byte Two-Register Struct-by-Value ABI (`Cpp.Abi16B`)

Implements SysV AMD64 & AAPCS64 two-register (`[i64, i64]`) value-ABI classification and
validation for trivially-copyable 16-byte integer/pointer structs (e.g., BoringSSL `CBS`,
`bssl::Span<const uint8_t>`, `pair<u64, u64>`, and packed `{ u32 a; u32 b; u64 c; }`):
* `isTwoRegIntStruct16B`: classifies non-union, non-polymorphic, trivially-copyable 16-byte
  structs (`sizeBytes == 16`, `alignBytes ≤ 8`, no `f64`/arrays/dtors/user copy-or-move ops).
* `abi16BParamGprCount` & `checkAbi16BSig`: enforces the 6-GPR flattened argument ceiling so
  16-byte structs never straddle into SysV AMD64's stack-passing rule at register slot 5.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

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

/-- Check whether `qt` recursively contains an `f64` type (incompatible with C0 multi-return/reg
bitcast), failing closed (`true`) on fuel exhaustion. -/
partial def qualTypeHasF64 (sym : SymbolTable) (qt : QualType) (fuel : Nat := 16) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
  | .f64 => true
  | .array e _ | .arrayExpr e _ | .optional e
  | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualTypeHasF64 sym e (fuel - 1)
  | .expected ok err =>
    qualTypeHasF64 sym ok (fuel - 1) || qualTypeHasF64 sym err (fuel - 1)
  | .tuple ts => ts.any fun t => qualTypeHasF64 sym t (fuel - 1)
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let subNm := manglePath p
    match sym.classes.get? subNm with
    | some ci => ci.fields.any fun f => qualTypeHasF64 sym f.ty (fuel - 1)
    | none =>
      match sym.typedefs.get? subNm with
      | some tgt => qualTypeHasF64 sym tgt (fuel - 1)
      | none => false
  | .anonAggregate _ flds => flds.any fun f => qualTypeHasF64 sym f.ty (fuel - 1)
  | _ => false

mutual
  /-- Recursively check whether `fields` contains any `mutable` data member (directly or inside
  a nested struct/class/array/anonymous aggregate), requiring `.memOnly` storage so `const`
  methods observe writes. -/
  partial def classHasMutableField (sym : SymbolTable) (fields : List FieldInfo)
      (fuel : Nat := 16) : Bool :=
    if fuel == 0 then true
    else fields.any fun f =>
      f.isMutable || qualTypeHasMutableField sym f.ty (fuel - 1)

  /-- Recursively check whether `qt` contains any `mutable` data member across structs, unions,
  arrays, std wrappers, and anonymous aggregates (failing closed on fuel exhaustion). -/
  partial def qualTypeHasMutableField (sym : SymbolTable) (qt : QualType)
      (fuel : Nat := 16) : Bool :=
    if fuel == 0 then true
    else match qt.ty with
    | .array e _ | .arrayExpr e _ | .optional e
    | .inplaceVector e _ | .inplaceVectorExpr e _ =>
      qualTypeHasMutableField sym e (fuel - 1)
    | .expected ok err =>
      qualTypeHasMutableField sym ok (fuel - 1) || qualTypeHasMutableField sym err (fuel - 1)
    | .tuple ts => ts.any fun t => qualTypeHasMutableField sym t (fuel - 1)
    | .structTag p _ | .unionTag p _ | .named p _ =>
      let subNm := manglePath p
      match sym.classes.get? subNm with
      | some subCi => classHasMutableField sym subCi.fields (fuel - 1)
      | none =>
        match sym.typedefs.get? subNm with
        | some tgt => qualTypeHasMutableField sym tgt (fuel - 1)
        | none => false
    | .anonAggregate _ flds =>
      flds.any fun f => f.isMutable || qualTypeHasMutableField sym f.ty (fuel - 1)
    | _ => false
end

/-- Recursively check whether `qt` contains a `mutable` field or a non-const pointer/ref/span/
smart-pointer capability directly or reachable through nested aggregates and polymorphic
subclasses (failing closed on fuel exhaustion, with cycle guarding on visited classes). -/
partial def qualTypeHasMutableOrPtrToMutable (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 16) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
  | .ptr e | .ref e | .rvalRef e | .span e | .uniquePtr e | .boringArray e =>
    !e.isConst || qualTypeHasMutableOrPtrToMutable sym e (fuel - 1) seen
  | .array e _ | .arrayExpr e _ | .optional e
  | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualTypeHasMutableOrPtrToMutable sym e (fuel - 1) seen
  | .expected ok err =>
    qualTypeHasMutableOrPtrToMutable sym ok (fuel - 1) seen ||
    qualTypeHasMutableOrPtrToMutable sym err (fuel - 1) seen
  | .tuple ts =>
    ts.any fun t => qualTypeHasMutableOrPtrToMutable sym t (fuel - 1) seen
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let subNm := manglePath p
    if seen.contains subNm then false
    else match sym.classes.get? subNm with
      | some subCi =>
        let ownHas := subCi.fields.any fun f =>
          f.isMutable || qualTypeHasMutableOrPtrToMutable sym f.ty (fuel - 1) (subNm :: seen)
        ownHas ||
        (subCi.isPolymorphic &&
          sym.classes.toList.any fun (derNm, derCi) =>
            derCi.ancestors.contains subNm && !seen.contains derNm &&
            derCi.fields.any fun f =>
              f.isMutable ||
              qualTypeHasMutableOrPtrToMutable sym f.ty (fuel - 1) (derNm :: subNm :: seen))
      | none =>
        match sym.typedefs.get? subNm with
        | some tgt => qualTypeHasMutableOrPtrToMutable sym tgt (fuel - 1) (subNm :: seen)
        | none => false
  | .anonAggregate _ flds =>
    flds.any fun f =>
      f.isMutable || qualTypeHasMutableOrPtrToMutable sym f.ty (fuel - 1) seen
  | _ => false

/-- Recursively check whether `qt` contains any pointer/reference/span/smart-pointer whose
pointee is `const` (including inside nested structs, unions, arrays, wrappers, and polymorphic
subclasses; fail-closed on fuel exhaustion). -/
partial def qualTypeHasConstPointee (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 16) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
  | .ptr e | .ref e | .rvalRef e | .span e | .uniquePtr e | .boringArray e =>
    e.isConst || qualTypeHasConstPointee sym e (fuel - 1) seen
  | .array e _ | .arrayExpr e _ | .optional e
  | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualTypeHasConstPointee sym e (fuel - 1) seen
  | .expected ok err =>
    qualTypeHasConstPointee sym ok (fuel - 1) seen ||
    qualTypeHasConstPointee sym err (fuel - 1) seen
  | .tuple ts =>
    ts.any fun t => qualTypeHasConstPointee sym t (fuel - 1) seen
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let subNm := manglePath p
    if seen.contains subNm then false
    else match sym.classes.get? subNm with
      | some subCi =>
        let ownHas := subCi.fields.any fun f =>
          qualTypeHasConstPointee sym f.ty (fuel - 1) (subNm :: seen)
        ownHas ||
        (subCi.isPolymorphic &&
          sym.classes.toList.any fun (derNm, derCi) =>
            derCi.ancestors.contains subNm && !seen.contains derNm &&
            derCi.fields.any fun f =>
              qualTypeHasConstPointee sym f.ty (fuel - 1) (derNm :: subNm :: seen))
      | none =>
        match sym.typedefs.get? subNm with
        | some tgt => qualTypeHasConstPointee sym tgt (fuel - 1) (subNm :: seen)
        | none => false
  | .anonAggregate _ flds =>
    flds.any fun f => qualTypeHasConstPointee sym f.ty (fuel - 1) seen
  | _ => false

/-- Recursively check whether a value of type `qt` can write through a non-const pointer/ref/span
or `mutable` field, or read raw pointer bits as an integer/scalar/enum (fail-closed on fuel
exhaustion). Used to block `ConstHolder -> MutHolder/IntHolder` casts and `const`-punning
unions. -/
partial def qualTypeHasWritableOrInt (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 16) (seen : List String := []) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
  | .ptr e | .ref e | .rvalRef e | .span e | .uniquePtr e | .boringArray e =>
    !e.isConst || qualTypeHasMutableOrPtrToMutable sym e (fuel - 1) seen
  | .bool | .int _ _ | .f64 | .enumTag _ _ | .fnPtr _ _ | .void => true
  | .array e _ | .arrayExpr e _ | .optional e
  | .inplaceVector e _ | .inplaceVectorExpr e _ =>
    qualTypeHasWritableOrInt sym e (fuel - 1) seen
  | .expected ok err =>
    qualTypeHasWritableOrInt sym ok (fuel - 1) seen ||
    qualTypeHasWritableOrInt sym err (fuel - 1) seen
  | .tuple ts =>
    ts.any fun t => qualTypeHasWritableOrInt sym t (fuel - 1) seen
  | .structTag p _ | .unionTag p _ | .named p _ =>
    let subNm := manglePath p
    if seen.contains subNm then false
    else match sym.classes.get? subNm with
      | some subCi =>
        let ownHas := subCi.fields.any fun f =>
          f.isMutable || qualTypeHasWritableOrInt sym f.ty (fuel - 1) (subNm :: seen)
        ownHas ||
        (subCi.isPolymorphic &&
          sym.classes.toList.any fun (derNm, derCi) =>
            derCi.ancestors.contains subNm && !seen.contains derNm &&
            derCi.fields.any fun f =>
              f.isMutable ||
              qualTypeHasWritableOrInt sym f.ty (fuel - 1) (derNm :: subNm :: seen))
      | none =>
        match sym.typedefs.get? subNm with
        | some tgt => qualTypeHasWritableOrInt sym tgt (fuel - 1) (subNm :: seen)
        | none => false
  | .anonAggregate _ flds =>
    flds.any fun f =>
      f.isMutable || qualTypeHasWritableOrInt sym f.ty (fuel - 1) seen
  | _ => false

/-- Check whether any field is a nested struct/union whose size is strictly smaller than `parentSz`,
which cannot be bit-extracted as a whole struct value in `C0.Lower`. A transparent single-field
`.regHandle` wrapper (e.g. `class expr : public object_ref` with sole field `__base` of equal size)
stays `.regHandle` even when its base `needsDtor`. -/
def hasSmallerStructField (sym : SymbolTable) (parentSz : Nat) (fields : List FieldInfo) : Bool :=
  match fields with
  | [f] =>
    match classNameOfQualType? sym f.ty with
    | some subNm =>
      match sym.classes.get? subNm with
      | some subCi =>
        if f.name == "__base" && subCi.sizeBytes == parentSz &&
            (subCi.kind == .regHandle parentSz) then false
        else subCi.sizeBytes < parentSz || subCi.needsDtor
      | none => false
    | none => false
  | _ =>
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
  if isPolymorphic || classHasMutableField sym fields then
    .memOnly
  else
    let hasAnonField := rawFields.any fun f => f.name.isNone
    let hasF64 := fields.any fun f => qualTypeHasF64 sym f.ty
    let hasArr := fields.any fun f => f.ty.ty matches .array _ _
    let isRegSz := sizeBytes == 1 || sizeBytes == 2 || sizeBytes == 4 || sizeBytes == 8
    if !isUnion && !hasAnonField && isRegSz && !hasF64 && !hasArr &&
        !hasSmallerStructField sym sizeBytes fields then
      .regHandle sizeBytes
    else if !isUnion && !hasAnonField then
      match flattenSroaFields sym fields with
      | some flat => .sroa flat
      | none => .memOnly
    else
      .memOnly

/-- True iff `qt` recursively contains a floating-point, array, union, or non-integer field
ineligible for two-GPR `[i64, i64]` packing. -/
partial def qualTypeDisallowsAbi16B (sym : SymbolTable) (qt : QualType)
    (fuel : Nat := 16) : Bool :=
  if fuel == 0 then true
  else match qt.ty with
  | .f64 | .array _ _ | .void | .auto | .nullptrTy | .ref _ | .rvalRef _ | .tuple _
  | .optional _ | .expected _ _ | .uniquePtr _ | .boringArray _ | .inplaceVector _ _ => true
  | .bool | .int _ _ | .ptr _ | .fnPtr _ _ | .enumTag _ _ => false
  | .span elem => qualTypeDisallowsAbi16B sym elem (fuel - 1)
  | .unionTag _ _ => true
  | .anonAggregate isU flds =>
    isU || flds.any fun f =>
      f.bitWidth.isSome || f.isMutable || qualTypeDisallowsAbi16B sym f.ty (fuel - 1)
  | .structTag [nm] _ | .named [nm] _ =>
    if let some ci := sym.classes.get? nm then
      ci.isUnion || ci.isPolymorphic || ci.needsDtor ||
        ci.isMoveOnly || ci.hasMoveCtor || ci.hasMoveAssign ||
        ci.hasCopyCtor || ci.hasCopyAssign || ci.hasDeletedCopyAssign ||
        ci.ctors.any (fun c => isCopyCtorSig ci.canonName c.params) ||
        ci.fields.any fun f =>
          f.bitWidth.isSome || f.isMutable || qualTypeDisallowsAbi16B sym f.ty (fuel - 1)
    else !sym.enums.contains nm
  | _ => true

/-- True iff `ci` is a trivially-copyable 16-byte integer/pointer struct eligible for SysV AMD64
and AAPCS64 two-register (`[i64, i64]`) pass/return-by-value ABI. -/
def isTwoRegIntStruct16B (sym : SymbolTable) (ci : ClassInfo) : Bool :=
  !ci.isUnion && !ci.isPolymorphic && !ci.needsDtor &&
  !ci.isMoveOnly && !ci.hasMoveCtor && !ci.hasMoveAssign &&
  !ci.hasCopyCtor && !ci.hasCopyAssign && !ci.hasDeletedCopyAssign &&
  !(ci.ctors.any fun c => isCopyCtorSig ci.canonName c.params) &&
  !ci.isLambdaClosure && !ci.canonName.startsWith "__cpp0_fnref_" &&
  (ci.kind matches .sroa _) &&
  ci.sizeBytes == 16 && ci.alignBytes ≤ 8 && !ci.fields.isEmpty &&
  ci.fields.all fun f =>
    f.bitWidth.isNone && !f.isMutable && !qualTypeDisallowsAbi16B sym f.ty

/-- If `qt` is a non-reference value `.sroa` class, return `(clsCanon, flattenedScalarFields)`. -/
def sroaFieldsOfValueQual? (sym : SymbolTable) (qt : QualType) :
    Option (String × List (String × QualType)) :=
  if qt.isAnyRef then none
  else match classNameOfQualType? sym qt with
  | some cls =>
    match sym.classes.get? cls with
    | some ci =>
      if isTwoRegIntStruct16B sym ci then none
      else match ci.kind with
        | .sroa flat => some (cls, flat)
        | _ => none
    | none => none
  | none => none

/-- True iff `qt` is a non-reference value type naming a `isTwoRegIntStruct16B` struct. -/
def isTwoRegIntStruct16BQual (sym : SymbolTable) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .structTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci => isTwoRegIntStruct16B sym ci
    | none => false
  | _ => false

/-- True iff `qt` is a 16-byte two-register value ABI type (`isTwoRegIntStruct16B` or `span<T>`). -/
def isAbi16BValueQual (sym : SymbolTable) (qt : QualType) : Bool :=
  if qt.isAnyRef then false
  else match qt.ty with
  | .span _ => true
  | _ => isTwoRegIntStruct16BQual sym qt

/-- Count how many GPR argument registers `qt` consumes when passed by value. -/
def abi16BParamGprCount (sym : SymbolTable) (qt : QualType) : Nat :=
  if qt.isAnyRef then 1
  else match qt.ty with
  | .f64 => 0
  | .span _ => 2
  | .structTag [nm] _ | .named [nm] _ =>
    match sym.classes.get? nm with
    | some ci =>
      if isTwoRegIntStruct16B sym ci then 2
      else match ci.kind with
        | .regHandle _ => 1
        | .sroa flat => flat.length
        | .memOnly => 1
    | none => 1
  | _ => 1

/-- Validate dual-arch SysV AMD64 / AAPCS64 GPR ceiling (`≤ 6` flattened GPR arguments, preventing
SysV 5-GPR straddle-to-stack) whenever a signature passes or returns a 16B struct or `span<T>`. -/
def checkAbi16BSig (sym : SymbolTable) (fnDesc : String)
    (params : List ParamDecl) (retTy : QualType) : Except String Unit := do
  let has16B :=
    isAbi16BValueQual sym retTy || params.any fun p => isAbi16BValueQual sym p.ty
  if !has16B then return ()
  let gprs := params.foldl (fun acc p => acc + abi16BParamGprCount sym p.ty) 0
  if gprs > 6 then
    throw (s!"function '{fnDesc}' with 16-byte struct/span value ABI requires {gprs} GPR " ++
      "arguments, exceeding the 6-register SysV/AAPCS64 ABI limit")
  if isAbi16BValueQual sym retTy then
    for p in params do
      if p.ty.ty == .f64 then
        throw (s!"f64 parameter is not supported alongside 16-byte multi-register return in " ++
          s!"'{fnDesc}'")

end LeanQbe.T.Frontend.C0.Cpp
