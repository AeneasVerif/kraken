module

public import LeanQbe.T.Frontend.C0.Syntax
public import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

/-!
# SysV LP64 Struct, Union, and Bitfield Layout

Computes deterministic byte sizes, natural alignments, field byte offsets, and little-endian
LSB-first non-straddling bitfield positions matching `gcc`/`clang` under SysV LP64.
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false

namespace LeanQbe.T.Frontend.C0

public section

/-- Location of a field within an aggregate (`struct` or `union`). -/
inductive FieldLoc : Type
  | regular (byteOff : Nat) (ty : C0Type) (size : Nat)
  | bitfield (unitByteOff : Nat) (unitBytes : Nat) (localBitOff : Nat) (width : Nat)
      (declaredTy : C0Type)

/-- Resolved layout of a `struct` or `union`. -/
structure AggregateLayout : Type where
  isUnion : Bool
  size : Nat
  align : Nat
  fields : List (String × FieldLoc)

/-- Type & aggregate layout environment for a C0 translation unit. -/
structure LayoutEnv : Type where
  typedefs : Std.HashMap String C0Type := {}
  structs : Std.HashMap String AggregateLayout := {}
  unions : Std.HashMap String AggregateLayout := {}

/-- Resolved inline `static const` lookup table metadata and canonical entry values. -/
structure ResolvedConstTable : Type where
  name : String
  elemTy : C0Type
  elemBits : Nat
  signed : Bool
  isBool : Bool
  vals : List Nat

end

/-! ## Compact Manual `Inhabited`, `BEq`, and `Repr` Instances (Opaque Bodies) -/

public instance instInhabitedFieldLoc : Inhabited FieldLoc := ⟨.regular 0 .void 0⟩
public instance instInhabitedAggregateLayout : Inhabited AggregateLayout :=
  ⟨{ isUnion := false, size := 0, align := 1, fields := [] }⟩
public instance instInhabitedLayoutEnv : Inhabited LayoutEnv := ⟨{}⟩
public instance instInhabitedResolvedConstTable : Inhabited ResolvedConstTable :=
  ⟨{ name := "", elemTy := .void, elemBits := 0, signed := false, isBool := false, vals := [] }⟩

public def FieldLoc.beq (a b : FieldLoc) : Bool :=
  match a, b with
  | .regular o1 t1 s1, .regular o2 t2 s2 => o1 == o2 && t1 == t2 && s1 == s2
  | .bitfield u1 ub1 l1 w1 t1, .bitfield u2 ub2 l2 w2 t2 =>
    u1 == u2 && ub1 == ub2 && l1 == l2 && w1 == w2 && t1 == t2
  | _, _ => false

public instance instBEqFieldLoc : BEq FieldLoc := ⟨FieldLoc.beq⟩

public def AggregateLayout.beq (a b : AggregateLayout) : Bool :=
  a.isUnion == b.isUnion && a.size == b.size && a.align == b.align && a.fields == b.fields

public instance instBEqAggregateLayout : BEq AggregateLayout := ⟨AggregateLayout.beq⟩

public def ResolvedConstTable.beq (a b : ResolvedConstTable) : Bool :=
  a.name == b.name && a.elemTy == b.elemTy && a.elemBits == b.elemBits &&
    a.signed == b.signed && a.isBool == b.isBool && a.vals == b.vals

public instance instBEqResolvedConstTable : BEq ResolvedConstTable := ⟨ResolvedConstTable.beq⟩

public def FieldLoc.reprPrec (fl : FieldLoc) (_ : Nat) : Std.Format :=
  .text (match fl with
    | .regular off ty sz => s!"FieldLoc.regular({off}, {repr ty}, {sz})"
    | .bitfield uo ub lo w ty => s!"FieldLoc.bitfield({uo}, {ub}, {lo}, {w}, {repr ty})")

public def AggregateLayout.reprPrec (l : AggregateLayout) (_ : Nat) : Std.Format :=
  .text s!"AggregateLayout(union={l.isUnion}, sz={l.size}, al={l.align}, n={l.fields.length})"

public def ResolvedConstTable.reprPrec (r : ResolvedConstTable) (_ : Nat) : Std.Format :=
  .text s!"ResolvedConstTable({r.name}, bits={r.elemBits}, n={r.vals.length})"

public instance instReprFieldLoc : Repr FieldLoc := ⟨FieldLoc.reprPrec⟩
public instance instReprAggregateLayout : Repr AggregateLayout := ⟨AggregateLayout.reprPrec⟩
public instance instReprResolvedConstTable : Repr ResolvedConstTable :=
  ⟨ResolvedConstTable.reprPrec⟩

public section

def alignUp (n a : Nat) : Nat :=
  if a ≤ 1 then n else ((n + a - 1) / a) * a

private def resolveTypeGo (env : LayoutEnv) : Nat → C0Type → Except String C0Type
  | 0, t => throw s!"cyclic typedef resolving {repr t}"
  | fuel + 1, .typedefRef nm => do
    match env.typedefs.get? nm with
    | some t' => resolveTypeGo env fuel t'
    | none => throw s!"unknown typedef '{nm}'"
  | fuel + 1, .ptr elem => do pure (.ptr (← resolveTypeGo env fuel elem))
  | fuel + 1, .fnPtr ret ps => do
    pure (.fnPtr (← resolveTypeGo env fuel ret) (← ps.mapM (resolveTypeGo env fuel)))
  | fuel + 1, .array elem len => do pure (.array (← resolveTypeGo env fuel elem) len)
  | fuel + 1, .tuple elems => do pure (.tuple (← elems.mapM (resolveTypeGo env fuel)))
  | _, t => pure t

/-- Expand `typedefRef` chains with a cycle limit. -/
def resolveType (env : LayoutEnv) (ty : C0Type) : Except String C0Type :=
  resolveTypeGo env 64 ty

private def layoutUnionFields (env : LayoutEnv) (tsa : C0Type → Except String (Nat × Nat)) :
    List FieldDecl → Nat → Nat → List (String × FieldLoc) →
    Except String (Nat × Nat × List (String × FieldLoc))
  | [], maxSize, maxAlign, outRev => pure (maxSize, maxAlign, outRev.reverse)
  | f :: rest, maxSize, maxAlign, outRev => do
    let fty ← resolveType env f.ty
    match f.bitWidth with
    | none =>
      let (sz, al) ← tsa fty
      let maxSize' := if sz > maxSize then sz else maxSize
      let maxAlign' := if al > maxAlign then al else maxAlign
      let outRev' := match f.name with
        | some nm => (nm, FieldLoc.regular 0 fty sz) :: outRev
        | none => outRev
      layoutUnionFields env tsa rest maxSize' maxAlign' outRev'
    | some w =>
      let (unitBytes, al) ← tsa fty
      let unitBits := unitBytes * 8
      if w > unitBits then
        throw s!"bitfield width {w} exceeds base type width {unitBits}"
      if w > 0 then
        let neededBytes := (w + 7) / 8
        let ms1 := if neededBytes > maxSize then neededBytes else maxSize
        let ms2 := if unitBytes > ms1 then unitBytes else ms1
        let ma' := if al > maxAlign then al else maxAlign
        let outRev' := match f.name with
          | some nm => (nm, FieldLoc.bitfield 0 unitBytes 0 w fty) :: outRev
          | none => outRev
        layoutUnionFields env tsa rest ms2 ma' outRev'
      else
        layoutUnionFields env tsa rest maxSize maxAlign outRev

private def layoutStructFields (env : LayoutEnv) (tsa : C0Type → Except String (Nat × Nat)) :
    List FieldDecl → Nat → Nat → List (String × FieldLoc) →
    Except String (Nat × Nat × List (String × FieldLoc))
  | [], bitCursor, maxAlign, outRev => pure (bitCursor, maxAlign, outRev.reverse)
  | f :: rest, bitCursor, maxAlign, outRev => do
    let fty ← resolveType env f.ty
    match f.bitWidth with
    | none =>
      match fty with
      | .array _ none =>
        if !rest.isEmpty then
          throw "flexible array member must be the last field of a struct"
      | _ => pure ()
      let (sz, al) ← tsa fty
      let byteOff := alignUp ((bitCursor + 7) / 8) al
      let bitCursor' := (byteOff + sz) * 8
      let maxAlign' := if al > maxAlign then al else maxAlign
      let outRev' := match f.name with
        | some nm => (nm, FieldLoc.regular byteOff fty sz) :: outRev
        | none => outRev
      layoutStructFields env tsa rest bitCursor' maxAlign' outRev'
    | some w =>
      let (unitBytes, al) ← tsa fty
      let unitBits := unitBytes * 8
      if unitBytes != 1 && unitBytes != 2 && unitBytes != 4 && unitBytes != 8 then
        throw s!"unsupported bitfield storage unit size {unitBytes}"
      if w > unitBits then
        throw s!"bitfield width {w} exceeds base type width {unitBits}"
      if w == 0 then
        layoutStructFields env tsa rest (alignUp bitCursor unitBits) maxAlign outRev
      else
        let unitStart := (bitCursor / unitBits) * unitBits
        let placedBit :=
          if bitCursor + w ≤ unitStart + unitBits then bitCursor
          else alignUp bitCursor unitBits
        let unitByteOff := (placedBit / unitBits) * unitBytes
        let localBitOff := placedBit % unitBits
        let bitCursor' := placedBit + w
        let maxAlign' := if al > maxAlign then al else maxAlign
        let outRev' := match f.name with
          | some nm => (nm, FieldLoc.bitfield unitByteOff unitBytes localBitOff w fty) :: outRev
          | none => outRev
        layoutStructFields env tsa rest bitCursor' maxAlign' outRev'

private def layoutAggregateWith (env : LayoutEnv) (tsa : C0Type → Except String (Nat × Nat))
    (isUnion : Bool) (fields : List FieldDecl) : Except String AggregateLayout := do
  if isUnion then
    let (maxSize, maxAlign, outFields) ← layoutUnionFields env tsa fields 0 1 []
    pure {
      isUnion := true, size := alignUp maxSize maxAlign, align := maxAlign, fields := outFields
    }
  else
    let (bitCursor, maxAlign, outFields) ← layoutStructFields env tsa fields 0 1 []
    let rawBytes := (bitCursor + 7) / 8
    pure {
      isUnion := false, size := alignUp rawBytes maxAlign, align := maxAlign, fields := outFields
    }

private def typeSizeAlignGo (env : LayoutEnv) : Nat → C0Type → Except String (Nat × Nat)
  | 0, ty => throw s!"type layout recursion limit exceeded for {repr ty}"
  | fuel + 1, ty => do
    match ← resolveType env ty with
    | .void => throw "cannot take size of void"
    | .bool => pure (1, 1)
    | .int _ bits =>
      let b := (bits + 7) / 8
      pure (b, b)
    | .f32 => pure (4, 4)
    | .f64 => pure (8, 8)
    | .v4f64 => pure (32, 32)
    | .v8f64 => pure (64, 64)
    | .ptr _ | .fnPtr _ _ => pure (8, 8)
    | .array elem (some len) =>
      let (sz, al) ← typeSizeAlignGo env fuel elem
      pure (sz * len, al)
    | .array elem none =>
      let (_, al) ← typeSizeAlignGo env fuel elem
      pure (0, al)
    | .structRef nm =>
      match env.structs.get? nm with
      | some lay => pure (lay.size, lay.align)
      | none => throw s!"incomplete or unknown struct '{nm}'"
    | .unionRef nm =>
      match env.unions.get? nm with
      | some lay => pure (lay.size, lay.align)
      | none => throw s!"incomplete or unknown union '{nm}'"
    | .anonAggregate isUnion fields =>
      let lay ← layoutAggregateWith env (typeSizeAlignGo env fuel) isUnion fields
      pure (lay.size, lay.align)
    | .tuple _ =>
      throw "tuple types have no C memory layout"
    | .typedefRef nm =>
      throw s!"unresolved typedef '{nm}'"

/-- Compute `(sizeof, alignof)` in bytes under SysV LP64.
Trailing flexible arrays `T[]` contribute `size = 0` and `align = alignof(T)`. -/
def typeSizeAlign (env : LayoutEnv) (ty : C0Type) : Except String (Nat × Nat) :=
  typeSizeAlignGo env 10000 ty

/-- Lay out a `struct` or `union` under SysV LP64. -/
def layoutAggregate (env : LayoutEnv) (isUnion : Bool) (fields : List FieldDecl) :
    Except String AggregateLayout :=
  layoutAggregateWith env (typeSizeAlignGo env 10000) isUnion fields

/-! ## LayoutEnv Construction -/

/-- Look up the `AggregateLayout` of a struct/union type. -/
def getAggregateLayout (env : LayoutEnv) (aggTy : C0Type) : Except String AggregateLayout := do
  match ← resolveType env aggTy with
  | .structRef nm =>
    match env.structs.get? nm with
    | some lay => pure lay
    | none => throw s!"unknown struct '{nm}'"
  | .unionRef nm =>
    match env.unions.get? nm with
    | some lay => pure lay
    | none => throw s!"unknown union '{nm}'"
  | .anonAggregate isUnion fields =>
    layoutAggregate env isUnion fields
  | t => throw s!"expected struct or union type, got {repr t}"

/-- Look up a named field inside a struct/union type. -/
def lookupField (env : LayoutEnv) (aggTy : C0Type) (fld : String) : Except String FieldLoc := do
  let lay ← getAggregateLayout env aggTy
  match lay.fields.find? (fun (nm, _) => nm == fld) with
  | some (_, loc) => pure loc
  | none => throw s!"field '{fld}' not found in aggregate"

/-- Return the byte offset of a regular field (or `unitByteOff` of a bitfield)
for layout testing. -/
def offsetOfField (env : LayoutEnv) (aggTy : C0Type) (fld : String) : Except String Nat := do
  match ← lookupField env aggTy fld with
  | .regular off _ _ => pure off
  | .bitfield unitOff _ _ _ _ => pure unitOff

/-- Look up the byte offset of a named field (or subfield `a.b.c`) inside a struct/union type.
For bitfields, returns the byte offset of the bitfield's enclosing storage unit. -/
def fieldByteOffset (env : LayoutEnv) (aggTy : C0Type) (fld : String) : Except String Nat := do
  let baseTy ← match ← resolveType env aggTy with
    | .ptr inner => resolveType env inner
    | t => pure t
  let parts := fld.splitOn "."
  match parts with
  | [] => throw "empty field name"
  | [f] => offsetOfField env baseTy f
  | _ =>
    let rec go (curTy : C0Type) : List String → Except String Nat
      | [] => pure 0
      | [lastFld] => offsetOfField env curTy lastFld
      | f :: rest => do
        match ← lookupField env curTy f with
        | .regular off subTy _ =>
          let restOff ← go subTy rest
          pure (off + restOff)
        | .bitfield _ _ _ _ _ =>
          throw s!"cannot access subfield '{f}' of bitfield in '{fld}'"
    go baseTy parts

/-! ## C0 Type Promotion, Expression Typing, and Static AST Analysis -/

def intLitType (v : Int) (suf : IntSuffix) (isDecimal : Bool) : C0Type :=
  match suf with
  | .ull | .ul => .u64
  | .ll | .l => if !isDecimal && v > (2^63 - 1 : Int) then .u64 else .i64
  | .u => if v >= 0 && v < 2^32 then .u32 else .u64
  | .none =>
    if isDecimal then
      if v >= -(2^31 : Int) && v < (2^31 : Int) then .i32
      else if v >= -(2^63 : Int) && v < (2^63 : Int) then .i64
      else .u64
    else
      if v >= -(2^31 : Int) && v < (2^31 : Int) then .i32
      else if v >= 0 && v < (2^32 : Int) then .u32
      else if v >= -(2^63 : Int) && v < (2^63 : Int) then .i64
      else .u64

def intPromote (ty : C0Type) : C0Type :=
  match ty with
  | .bool => .i32
  | .int _ n => if n < 32 then .i32 else ty
  | _ => ty

def usualArithType (t1 t2 : C0Type) : Except String C0Type := do
  if t1 == .f64 || t2 == .f64 then pure .f64
  else
    let p1 := intPromote t1
    let p2 := intPromote t2
    match p1, p2 with
    | .int s1 n1, .int s2 n2 =>
      if s1 == s2 then pure (.int s1 (Nat.max n1 n2))
      else if !s1 && n1 >= n2 then pure p1
      else if !s2 && n2 >= n1 then pure p2
      else if s1 && n1 > n2 then pure p1
      else pure p2
    | _, _ => throw s!"invalid operands for arithmetic conversion: {repr t1}, {repr t2}"

def bitfieldValueType (env : LayoutEnv) (declTy : C0Type) (width : Nat) : Except String C0Type := do
  match ← resolveType env declTy with
  | .bool => pure .bool
  | .int true _ => pure (if width <= 32 then .i32 else .i64)
  | .int false w => if w <= 32 && width < 32 then pure .i32 else pure (.int false w)
  | t => throw s!"unsupported bitfield type {repr t}"

private def isNullPtrConstGo : Expr → Bool
  | .null | .intLit 0 _ _ => true
  | .cast (.ptr .void) e => isNullPtrConstGo e
  | _ => false

def isNullPtrConst (e : Expr) : Bool :=
  isNullPtrConstGo e

private def isArithType : C0Type → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

private def isPtrOrFnPtr : C0Type → Bool
  | .ptr _ | .fnPtr _ _ => true
  | _ => false

def condResultType (env : LayoutEnv) (t1 t2 : C0Type) (e1 e2 : Expr) : Except String C0Type := do
  let r1 ← resolveType env t1
  let r2 ← resolveType env t2
  if isArithType r1 && isArithType r2 then
    usualArithType r1 r2
  else
    match r1 with
    | .ptr p1 =>
      match r2 with
      | .ptr p2 => pure (if p1 == .void then .ptr p2 else .ptr p1)
      | .fnPtr ret ps =>
        if p1 == .void && isNullPtrConst e1 then pure (.fnPtr ret ps)
        else if isNullPtrConst e2 then pure r1
        else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
      | _ =>
        if isNullPtrConst e2 then pure r1
        else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
    | .fnPtr ret1 ps1 =>
      match r2 with
      | .fnPtr ret2 ps2 =>
        if ret1 == ret2 && ps1 == ps2 then pure (.fnPtr ret1 ps1)
        else throw s!"incompatible '?:' function-pointer types {repr r1}, {repr r2}"
      | .ptr .void =>
        if isNullPtrConst e2 then pure (.fnPtr ret1 ps1)
        else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
      | _ =>
        if isNullPtrConst e2 then pure r1
        else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
    | _ =>
      if isPtrOrFnPtr r2 then
        if isNullPtrConst e1 then pure r2
        else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
      else if r1 == r2 then pure r1
      else throw s!"incompatible '?:' types {repr r1}, {repr r2}"

private def c0IntrinsicRetTy? (fn : String) : Option C0Type :=
  if fn == "c0_rotl32" || fn == "c0_rotr32" || fn == "c0_clz32" ||
      fn == "c0_ctz32" || fn == "c0_popcnt32" then some .u32
  else if fn == "c0_rotl64" || fn == "c0_rotr64" || fn == "c0_clz64" ||
      fn == "c0_ctz64" || fn == "c0_popcnt64" || fn == "c0_f64_to_bits" ||
      fn == "c0_f64_to_u64_sat" then some .u64
  else if fn == "c0_bits_to_f64" || fn == "c0_f64_abs" || fn == "c0_f64_sqrt" ||
      fn == "c0_f64_fma" || fn == "c0_f64_min" || fn == "c0_f64_max" ||
      fn == "c0_v4f64_hsum" || fn == "c0_v8f64_hsum" then some .f64
  else if fn == "c0_v4f64_zero" || fn == "c0_v4f64_splat" || fn == "c0_v4f64_loadu" ||
      fn == "c0_v4f64_loadu_f32" || fn == "c0_v4f64_add" || fn == "c0_v4f64_sub" ||
      fn == "c0_v4f64_mul" || fn == "c0_v4f64_fma" || fn == "c0_v4f64_abs" then some .v4f64
  else if fn == "c0_v8f64_zero" || fn == "c0_v8f64_splat" || fn == "c0_v8f64_loadu" ||
      fn == "c0_v8f64_add" || fn == "c0_v8f64_sub" || fn == "c0_v8f64_mul" ||
      fn == "c0_v8f64_fma" || fn == "c0_v8f64_abs" then some .v8f64
  else if fn == "c0_v4f64_storeu" || fn == "c0_v8f64_storeu" ||
      fn == "c0_prefetch0" || fn == "c0_prefetch1" then some .void
  else none

private def isPtrType : C0Type → Bool
  | .ptr _ => true
  | _ => false

private def inferExprTypeGo (env : LayoutEnv) (lookupVar : String → Except String C0Type)
    (lookupFnRet : String → Except String C0Type) (forSizeof : Bool)
    (isFnSym : String → Bool) (decayArray : Bool) : Expr → Except String C0Type := fun e => do
  let maybeDecay (t : C0Type) : C0Type :=
    if decayArray then match t with | .array elem _ => .ptr elem | _ => t else t
  let fieldRes (agg : C0Type) (fld : String) : Except String C0Type := do
    match ← lookupField env agg fld with
    | .regular _ fty _ => pure (maybeDecay (← resolveType env fty))
    | .bitfield _ _ _ w fty => bitfieldValueType env fty w
  match e with
  | .intLit v suf isDec => pure (intLitType v suf isDec)
  | .floatLit _ => pure .f64
  | .boolLit _ => pure (if forSizeof then .i32 else .bool)
  | .null => pure (.ptr .void)
  | .var nm => pure (maybeDecay (← lookupVar nm))
  | .cast ty _ => resolveType env ty
  | .sizeofTy _ | .sizeofExpr _ | .offsetof _ _ => pure .u64
  | .unary op sub =>
    match op with
    | .pos | .neg | .bitnot =>
      let t ← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true sub
      pure (if t == .f64 then .f64 else intPromote t)
    | .lognot => pure (if forSizeof then .i32 else .bool)
    | .deref =>
      let pt ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true sub)
      match pt with
      | .ptr elem => pure (maybeDecay (← resolveType env elem))
      | .fnPtr ret ps => pure (.fnPtr ret ps)
      | t => throw s!"cannot dereference {repr t}"
    | .addrOf =>
      match sub with
      | .var nm =>
        if isFnSym nm then resolveType env (← lookupVar nm)
        else pure (.ptr (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym false sub))
      | _ => pure (.ptr (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym false sub))
  | .binary op a b =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor =>
      pure (if forSizeof then .i32 else .bool)
    | .shl | .shr =>
      pure (intPromote (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true a))
    | .add =>
      let ta ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true a)
      let tb ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true b)
      if isPtrType ta then pure ta
      else if isPtrType tb then pure tb
      else usualArithType ta tb
    | .sub =>
      let ta ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true a)
      let tb ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true b)
      if isPtrType ta then
        if isPtrType tb then pure .i64 else pure ta
      else usualArithType ta tb
    | _ =>
      let ta ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true a)
      let tb ← resolveType env
        (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true b)
      usualArithType ta tb
  | .ternary _ t f =>
    let tt ← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true t
    let ft ← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true f
    condResultType env tt ft t f
  | .field b fld =>
    let tb ← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym false b
    fieldRes tb fld
  | .arrow p fld =>
    let pt ← resolveType env
      (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true p)
    match pt with
    | .ptr agg => fieldRes agg fld
    | t => throw s!"'->' on non-pointer {repr t}"
  | .index a _ =>
    let aty ← resolveType env
      (← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true a)
    match aty with
    | .ptr elem | .array elem _ => pure (maybeDecay (← resolveType env elem))
    | t => throw s!"index on non-pointer {repr t}"
  | .call fn _ =>
    match c0IntrinsicRetTy? fn with
    | some t => pure t
    | none => resolveType env (← lookupFnRet fn)
  | .callInd callee _ =>
    let ct ← inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym true callee
    match ← resolveType env ct with
    | .fnPtr ret _ => resolveType env ret
    | t => throw s!"cannot call non-function-pointer value of type {repr t}"

def inferExprType (env : LayoutEnv) (lookupVar : String → Except String C0Type)
    (lookupFnRet : String → Except String C0Type) (e : Expr)
    (decayArray : Bool := true) (forSizeof : Bool := false)
    (isFnSym : String → Bool := fun _ => false) : Except String C0Type :=
  inferExprTypeGo env lookupVar lookupFnRet forSizeof isFnSym decayArray e

/-- Statically evaluate an integer constant expression in the given `LayoutEnv`,
enum/const map, and extra non-scalar variable type map (e.g. for `sizeof(tbl)`). -/
def evalConstIntExprWithVars (env : LayoutEnv) (consts : Std.HashMap String Int := {})
    (varTy? : String → Option C0Type) : Expr → Except String Int :=
  evalConstIntWith consts.get? fun
    | .sizeofTy ty => do
      let (sz, _) ← typeSizeAlign env ty
      pure (Int.ofNat sz)
    | .sizeofExpr e => do
      let ty ← inferExprType env (fun nm =>
        match varTy? nm with
        | some t => pure t
        | none =>
          match consts.get? nm with
          | some v => pure (intLitType v .none true)
          | none => throw s!"unknown constant/var '{nm}' in sizeof")
        (fun fn => throw s!"unknown function '{fn}' in sizeof") e false true
      let (sz, _) ← typeSizeAlign env ty
      pure (Int.ofNat sz)
    | .offsetof ty fld => do
      let off ← fieldByteOffset env ty fld
      pure (Int.ofNat off)
    | e => throw s!"unsupported expression in constant integer expression: {repr e}"

/-- Statically evaluate an integer constant expression in the given `LayoutEnv` and
enum/const map. -/
def evalConstIntExpr (env : LayoutEnv) (consts : Std.HashMap String Int := {}) :
    Expr → Except String Int :=
  evalConstIntExprWithVars env consts (fun _ => none)

/-- Resolve and validate a top-level `static const` lookup table declaration.
When `allowRodata := false` (default), enforces inline bounds `total_bits ≤ 64` (bit-packed)
or `len ≤ 16` (inline `.ult` tree). When `allowRodata := true`, accepts arbitrary-length
byte/word/bool tables for first-class `Module.rodata` emission. -/
def resolveConstTable (env : LayoutEnv) (consts : Std.HashMap String Int)
    (td : ConstTableDecl) (allowRodata : Bool := false) : Except String ResolvedConstTable := do
  let elemTy ← resolveType env td.elemTy
  let (elemBits, signed, isBool) ← match elemTy with
    | .bool => pure (1, false, true)
    | .int s w =>
      if w == 8 || w == 16 || w == 32 || w == 64 then pure (w, s, false)
      else throw s!"constant table '{td.name}' integer width {w} is not supported"
    | _ =>
      throw s!"constant table '{td.name}' element type {repr elemTy} must be bool or integer"
  let declLen? ← td.lenExpr.mapM fun le => do
    let n ← evalConstIntExpr env consts le
    if n ≤ 0 then
      throw s!"constant table '{td.name}' length must be positive, got {n}"
    pure n.toNat
  let vals ← match td.init with
    | .exprs items => do
      if items.isEmpty then
        throw s!"constant table '{td.name}' cannot be empty"
      let raw ← items.mapM (evalConstIntExpr env consts)
      let norm := raw.map fun v =>
        if isBool then (if v == 0 then 0 else 1) else (BitVec.ofInt elemBits v).toNat
      match declLen? with
      | none => pure norm
      | some n =>
        if norm.length > n then
          throw s!"excess elements ({norm.length} > {n}) in constant table '{td.name}'"
        else if norm.length == n then pure norm
        else pure (norm ++ List.replicate (n - norm.length) 0)
    | .strLit s => do
      if elemBits != 8 || isBool then
        throw s!"string initializer for '{td.name}' requires 8-bit integer element type"
      let raw := s.toUTF8.toList.map (·.toNat)
      match declLen? with
      | none => pure (raw ++ [0])
      | some n =>
        if raw.length > n then
          throw s!"initializer-string too long ({raw.length} > {n}) for '{td.name}'"
        else if raw.length == n then pure raw
        else pure (raw ++ List.replicate (n - raw.length) 0)
  if vals.isEmpty then
    throw s!"constant table '{td.name}' cannot be empty"
  let totalBits := vals.length * elemBits
  if !allowRodata && totalBits > 64 && vals.length > 16 then
    throw s!"inline constant table '{td.name}' ({vals.length} entries, {totalBits} bits) {
      ""}exceeds limit (total_bits ≤ 64 or len ≤ 16); use c0_rodata_blob!"
  pure { name := td.name, elemTy, elemBits, signed, isBool, vals }

/-- True when a `ConstTableDecl` element type is handled by `ConstStructLower`
(struct, union, pointer, or function pointer) rather than scalar `resolveConstTable`. -/
def isConstStructElemTy (env : LayoutEnv) (ty : C0Type) : Except String Bool := do
  match ← resolveType env ty with
  | .fnPtr _ _ | .ptr _ | .structRef _ | .unionRef _ | .anonAggregate _ _ => pure true
  | _ => pure false

/-- Resolve the concrete type of a `ConstStructDecl` (filling in unsized array lengths). -/
def resolveConstStructTy (env : LayoutEnv) (consts : Std.HashMap String Int)
    (sd : ConstStructDecl) : Except String C0Type := do
  let rty ← resolveType env sd.ty
  match rty with
  | .array elem none =>
    let len ← match sd.lenExpr with
      | some le =>
        let n ← evalConstIntExpr env consts le
        if n ≤ 0 then
          throw s!"constant object '{sd.name}' array length must be positive, got {n}"
        pure n.toNat
      | none =>
        match sd.init with
        | .brace items =>
          if items.isEmpty then
            throw s!"unsized constant array '{sd.name}' cannot have an empty initializer"
          pure items.length
        | .strLit s => pure (s.toUTF8.size + 1)
        | .expr _ =>
          throw s!"unsized constant array '{sd.name}' requires brace or string initializer"
    pure (.array elem (some len))
  | .array elem (some n) =>
    if n == 0 then
      throw s!"constant array '{sd.name}' length must be positive"
    pure (.array elem (some n))
  | other => pure other

private def insertEnumConsts :
    List (String × Int) → Std.HashMap String Int → Std.HashMap String Int
  | [], m => m
  | (nm, v) :: rest, m => insertEnumConsts rest (m.insert nm v)

private def buildLayoutEnvGo (allowRodata : Bool) :
    List Decl → LayoutEnv → Std.HashMap String Int → Std.HashMap String ResolvedConstTable →
    Std.HashMap String C0Type → Except String LayoutEnv
  | [], env, _, _, _ => pure env
  | d :: rest, env, constMap, tblMap, csTyMap => do
    match d with
    | .typedef nm ty =>
      buildLayoutEnvGo allowRodata rest { env with typedefs := env.typedefs.insert nm ty }
        constMap tblMap csTyMap
    | .structDef sd =>
      let lay ← layoutAggregate env sd.isUnion sd.fields
      let env' :=
        if sd.isUnion then { env with unions := env.unions.insert sd.name lay }
        else { env with structs := env.structs.insert sd.name lay }
      buildLayoutEnvGo allowRodata rest env' constMap tblMap csTyMap
    | .enumConsts items =>
      buildLayoutEnvGo allowRodata rest env (insertEnumConsts items constMap) tblMap csTyMap
    | .constTable td =>
      if constMap.contains td.name || tblMap.contains td.name || csTyMap.contains td.name then
        throw s!"duplicate top-level constant '{td.name}'"
      if ← isConstStructElemTy env td.elemTy then
        let init : ConstInitVal := match td.init with
          | .exprs es => .brace (es.map fun e => (none, .expr e))
          | .strLit s => .strLit s
        let sd : ConstStructDecl := {
          ty := .array td.elemTy none
          name := td.name
          init
          lenExpr := td.lenExpr
        }
        let cty ← resolveConstStructTy env constMap sd
        buildLayoutEnvGo allowRodata rest env constMap tblMap (csTyMap.insert td.name cty)
      else
        let r ← resolveConstTable env constMap td allowRodata
        buildLayoutEnvGo allowRodata rest env constMap (tblMap.insert td.name r) csTyMap
    | .constStruct sd =>
      if constMap.contains sd.name || tblMap.contains sd.name || csTyMap.contains sd.name then
        throw s!"duplicate top-level constant '{sd.name}'"
      let cty ← resolveConstStructTy env constMap sd
      buildLayoutEnvGo allowRodata rest env constMap tblMap (csTyMap.insert sd.name cty)
    | .staticAssert cond msg =>
      let tblTy? := fun nm =>
        match tblMap.get? nm with
        | some t => some (C0Type.array t.elemTy (some t.vals.length))
        | none => csTyMap.get? nm
      let res ← evalConstIntExprWithVars env constMap tblTy? cond
      if res == 0 then
        throw s!"static assertion failed: \"{msg}\""
      buildLayoutEnvGo allowRodata rest env constMap tblMap csTyMap
    | _ => buildLayoutEnvGo allowRodata rest env constMap tblMap csTyMap

/-- Build a `LayoutEnv` from all `typedef`, `struct`/`union`, and `enum` declarations
in a `TranslationUnit`, checking top-level `static const` tables and `_Static_assert`s. -/
def buildLayoutEnv (tu : TranslationUnit) (allowRodata : Bool := false) :
    Except String LayoutEnv :=
  buildLayoutEnvGo allowRodata tu.decls {} {} {} {}

private def buildConstTablesGo (env : LayoutEnv) (allowRodata : Bool) :
    List Decl → Std.HashMap String Int → Std.HashSet String → List ResolvedConstTable →
    Except String (List ResolvedConstTable)
  | [], _, _, outRev => pure outRev.reverse
  | d :: rest, constMap, seen, outRev => do
    match d with
    | .enumConsts items =>
      buildConstTablesGo env allowRodata rest (insertEnumConsts items constMap) seen outRev
    | .constTable td =>
      if constMap.contains td.name || seen.contains td.name then
        throw s!"duplicate top-level constant '{td.name}'"
      if ← isConstStructElemTy env td.elemTy then
        buildConstTablesGo env allowRodata rest constMap (seen.insert td.name) outRev
      else
        let r ← resolveConstTable env constMap td allowRodata
        buildConstTablesGo env allowRodata rest constMap (seen.insert td.name) (r :: outRev)
    | .constStruct sd =>
      if constMap.contains sd.name || seen.contains sd.name then
        throw s!"duplicate top-level constant '{sd.name}'"
      buildConstTablesGo env allowRodata rest constMap (seen.insert sd.name) outRev
    | _ => buildConstTablesGo env allowRodata rest constMap seen outRev

/-- Collect all resolved `static const` tables in a `TranslationUnit` in order. -/
def buildConstTables (env : LayoutEnv) (tu : TranslationUnit) (allowRodata : Bool := false) :
    Except String (List ResolvedConstTable) :=
  buildConstTablesGo env allowRodata tu.decls {} {} []

def setUnion (a b : Std.HashMap String Unit) : Std.HashMap String Unit :=
  b.fold (fun acc x _ => acc.insert x ()) a

private def lvalMutatedLocalGo : LVal → Option String
  | .var x => some x
  | .dot b _ => lvalMutatedLocalGo b
  | _ => none

def lvalMutatedLocal (lv : LVal) : Option String :=
  lvalMutatedLocalGo lv

private def listAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || listAny p xs

private def stmtHasBreakGo : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .breakStmt => true
    | .block ss => listAny (stmtHasBreakGo fuel) ss
    | .ifStmt _ t (some e) => stmtHasBreakGo fuel t || stmtHasBreakGo fuel e
    | .ifStmt _ t none => stmtHasBreakGo fuel t
    | .labelStmt _ inner => stmtHasBreakGo fuel inner
    | _ => false

def stmtHasBreak (s : Stmt) : Bool := stmtHasBreakGo 100000 s

private def stmtHasContinueGo : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .continueStmt => true
    | .block ss => listAny (stmtHasContinueGo fuel) ss
    | .ifStmt _ t (some e) => stmtHasContinueGo fuel t || stmtHasContinueGo fuel e
    | .ifStmt _ t none => stmtHasContinueGo fuel t
    | .switchStmt _ arms => listAny (fun a => listAny (stmtHasContinueGo fuel) a.body) arms
    | .labelStmt _ inner => stmtHasContinueGo fuel inner
    | _ => false

def stmtHasContinue (s : Stmt) : Bool := stmtHasContinueGo 100000 s

private def stmtHasAnyLabelGo : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .labelStmt _ _ => true
    | .block ss => listAny (stmtHasAnyLabelGo fuel) ss
    | .ifStmt _ t (some e) => stmtHasAnyLabelGo fuel t || stmtHasAnyLabelGo fuel e
    | .ifStmt _ t none => stmtHasAnyLabelGo fuel t
    | _ => false

def stmtHasAnyLabel (s : Stmt) : Bool := stmtHasAnyLabelGo 100000 s

private def stmtHasGotoGo (lbl : String) : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .gotoStmt l => l == lbl
    | .block ss => listAny (stmtHasGotoGo lbl fuel) ss
    | .ifStmt _ t (some e) => stmtHasGotoGo lbl fuel t || stmtHasGotoGo lbl fuel e
    | .ifStmt _ t none => stmtHasGotoGo lbl fuel t
    | .whileStmt _ b | .doWhileStmt b _ | .forStmt _ _ _ b => stmtHasGotoGo lbl fuel b
    | .switchStmt _ arms => listAny (fun a => listAny (stmtHasGotoGo lbl fuel) a.body) arms
    | .labelStmt _ inner => stmtHasGotoGo lbl fuel inner
    | _ => false

def stmtHasGoto (lbl : String) (s : Stmt) : Bool := stmtHasGotoGo lbl 100000 s

private def isConstTrueExpr : Expr → Bool
  | .boolLit true => true
  | .intLit v _ _ => v != 0
  | _ => false

private def stmtBlockFallThroughWith (mft : Stmt → Bool) : List Stmt → Bool → Bool
  | [], reach => reach
  | st :: rest, reach =>
    let reach' := match st with
      | .labelStmt _ inner => mft inner
      | _ => reach && mft st
    stmtBlockFallThroughWith mft rest reach'

private def stmtMayFallThroughGo : Nat → Stmt → Bool
  | 0, _ => true
  | fuel + 1, s =>
    match s with
    | .retStmt _ | .breakStmt | .continueStmt | .gotoStmt _ => false
    | .ifStmt _ t (some e) => stmtMayFallThroughGo fuel t || stmtMayFallThroughGo fuel e
    | .ifStmt _ _ none => true
    | .whileStmt cond b => !(isConstTrueExpr cond && !stmtHasBreak b)
    | .forStmt _ none _ b => stmtHasBreak b
    | .switchStmt _ arms =>
      if !(listAny (·.hasDefault) arms) ||
          listAny (fun a => listAny stmtHasBreak a.body) arms then true
      else match arms.getLast? with
        | some last => stmtBlockFallThroughWith (stmtMayFallThroughGo fuel) last.body true
        | none => true
    | .block ss => stmtBlockFallThroughWith (stmtMayFallThroughGo fuel) ss true
    | .labelStmt _ inner => stmtMayFallThroughGo fuel inner
    | _ => true

def stmtMayFallThrough (s : Stmt) : Bool := stmtMayFallThroughGo 100000 s

def stmtBlockFallThrough (ss : List Stmt) : Bool :=
  stmtBlockFallThroughWith stmtMayFallThrough ss true

private def blockAlwaysExitsWith (ael : Stmt → Bool) : List Stmt → Bool
  | [] => false
  | st :: rest =>
    if ael st && !(listAny stmtHasAnyLabel rest) then true
    else blockAlwaysExitsWith ael rest

private def stmtAlwaysExitsLoopGo (inNestedBreakScope : Bool) : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .retStmt _ => true
    | .breakStmt => !inNestedBreakScope
    | .ifStmt _ t (some e) =>
      stmtAlwaysExitsLoopGo inNestedBreakScope fuel t &&
        stmtAlwaysExitsLoopGo inNestedBreakScope fuel e
    | .labelStmt _ inner => stmtAlwaysExitsLoopGo inNestedBreakScope fuel inner
    | .block ss => blockAlwaysExitsWith (stmtAlwaysExitsLoopGo inNestedBreakScope fuel) ss
    | _ => false

def stmtAlwaysExitsLoop (inNestedBreakScope : Bool) (s : Stmt) : Bool :=
  stmtAlwaysExitsLoopGo inNestedBreakScope 100000 s

private def blockMutatedWith (onlyBackEdge inNestedBreakScope : Bool)
    (mutFn : Stmt → Std.HashMap String Unit) (acc : Std.HashMap String Unit) :
    List Stmt → Std.HashMap String Unit
  | [] => acc
  | st :: rest =>
    let acc' := setUnion acc (mutFn st)
    if onlyBackEdge && !stmtHasContinue st && stmtAlwaysExitsLoop inNestedBreakScope st &&
        !(listAny stmtHasAnyLabel rest) then acc'
    else blockMutatedWith onlyBackEdge inNestedBreakScope mutFn acc' rest

private def stmtMutatedLocalsGo (onlyBackEdge : Bool) :
    Nat → Bool → Stmt → Std.HashMap String Unit
  | 0, _, _ => {}
  | fuel + 1, inNestedBreakScope, s =>
    if onlyBackEdge && !stmtHasContinue s && stmtAlwaysExitsLoop inNestedBreakScope s then {}
    else match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .decl _ _ _
    | .retStmt _ | .assumeStmt _ | .checkStmt _ _ | .assertStmt _ _
    | .staticAssertStmt _ _ => {}
    | .assign lv _ _ | .incDec lv _ =>
      match lvalMutatedLocal lv with
      | some x => ({} : Std.HashMap String Unit).insert x ()
      | none => {}
    | .callStmt lhs _ _ | .callIndStmt lhs _ _ =>
      lhs.foldl (fun acc tgt =>
        match tgt with
        | .lval lv => match lvalMutatedLocal lv with | some x => acc.insert x () | none => acc
        | .decl _ _ | .discard => acc) {}
    | .ifStmt _ t e? =>
      let mt := stmtMutatedLocalsGo onlyBackEdge fuel inNestedBreakScope t
      match e? with
      | some e => setUnion mt (stmtMutatedLocalsGo onlyBackEdge fuel inNestedBreakScope e)
      | none => mt
    | .whileStmt _ b | .doWhileStmt b _ => stmtMutatedLocalsGo onlyBackEdge fuel true b
    | .forStmt init? _ step? b =>
      let mi := match init? with
        | some i => stmtMutatedLocalsGo onlyBackEdge fuel true i
        | none => {}
      let ms := match step? with
        | some st => stmtMutatedLocalsGo onlyBackEdge fuel true st
        | none => {}
      setUnion mi (setUnion ms (stmtMutatedLocalsGo onlyBackEdge fuel true b))
    | .switchStmt _ arms =>
      arms.foldl (fun acc a =>
        a.body.foldl (fun acc' st =>
          setUnion acc' (stmtMutatedLocalsGo onlyBackEdge fuel true st)) acc) {}
    | .block ss =>
      blockMutatedWith onlyBackEdge inNestedBreakScope
        (stmtMutatedLocalsGo onlyBackEdge fuel inNestedBreakScope) {} ss
    | .labelStmt _ st => stmtMutatedLocalsGo onlyBackEdge fuel inNestedBreakScope st

def stmtMutatedLocals (onlyBackEdge inNestedBreakScope : Bool) (s : Stmt) :
    Std.HashMap String Unit :=
  stmtMutatedLocalsGo onlyBackEdge 100000 inNestedBreakScope s

set_option compiler.extract_closed true in
/-- Pack a list of `w`-bit values into a single 64-bit word (entry `k` at bit offset `k * w`). -/
@[expose] def packBvList (w : Nat) (vals : List (BitVec w)) : BitVec 64 :=
  (vals.zipIdx).foldl (fun acc (v, k) => acc ||| (v.setWidth 64 <<< (k * w))) 0#64

set_option compiler.extract_closed true in
/-- Pack canonical natural-number table entries into a 64-bit word (`w` bits per entry). -/
@[expose] def packBvListNat (w : Nat) (vals : List Nat) : BitVec 64 :=
  packBvList w (vals.map (BitVec.ofNat w))

private def validateFixedArrayDimsGo (env : LayoutEnv) : Nat → C0Type → Except String Unit
  | 0, _ => throw "stack array dimension nesting limit exceeded"
  | fuel + 1, ty => do
    match ← resolveType env ty with
    | .array elem (some n) =>
      if n == 0 then throw "zero-length stack array is not supported"
      validateFixedArrayDimsGo env fuel elem
    | .array _ none => throw "incomplete stack array without explicit length is not supported"
    | .void => throw "array element type cannot be 'void'"
    | _ => pure ()

/-- Validate that a stack array type has explicit positive constant lengths on all dimensions. -/
def validateFixedArrayDims (env : LayoutEnv) (ty : C0Type) : Except String Unit :=
  validateFixedArrayDimsGo env 10000 ty

private def fieldsNeedStackMem (env : LayoutEnv) (recFn : C0Type → Except String Bool) :
    List (String × FieldLoc) → Except String Bool
  | [] => pure false
  | (_, loc) :: rest => do
    match loc with
    | .regular _ fty _ =>
      let rf ← resolveType env fty
      match rf with
      | .array _ _ | .f64 => pure true
      | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
        if ← recFn rf then pure true else fieldsNeedStackMem env recFn rest
      | _ => fieldsNeedStackMem env recFn rest
    | .bitfield _ _ _ _ _ => fieldsNeedStackMem env recFn rest

private def aggregateNeedsStackMemGo (env : LayoutEnv) : Nat → C0Type → Except String Bool
  | 0, _ => pure true
  | fuel + 1, ty => do
    let rty ← resolveType env ty
    let lay ← getAggregateLayout env rty
    if lay.size != 1 && lay.size != 2 && lay.size != 4 && lay.size != 8 then
      return true
    fieldsNeedStackMem env (aggregateNeedsStackMemGo env fuel) lay.fields

/-- True if aggregate `ty` cannot live in a single packed integer SSA register (`size ∉ {1,2,4,8}`
or recursively contains a fixed array, `f64`, or non-register sub-aggregate). -/
def aggregateNeedsStackMem (env : LayoutEnv) (ty : C0Type)
    (fuel : Nat := 32) : Except String Bool :=
  aggregateNeedsStackMemGo env fuel ty

/-- True if a local declaration of type `ty` is inherently `.memOnly` (stack-allocated via
`Expr.stackalloc`): fixed-size arrays or aggregates failing `aggregateNeedsStackMem`. -/
def isMemOnlyLocalType (env : LayoutEnv) (ty : C0Type) : Except String Bool := do
  let rty ← resolveType env ty
  match rty with
  | .array _ _ =>
    validateFixedArrayDims env rty
    pure true
  | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
    aggregateNeedsStackMem env rty
  | _ => pure false

private def addrTargetRootsAtVar (nm : String) : Expr → Bool
  | .var x => x == nm
  | .field b _ => addrTargetRootsAtVar nm b
  | .index a _ => addrTargetRootsAtVar nm a
  | _ => false

private def exprTakesAddrOfLocalGo (nm : String) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e with
    | .unary .addrOf sub => addrTargetRootsAtVar nm sub || exprTakesAddrOfLocalGo nm fuel sub
    | .unary _ sub | .cast _ sub | .sizeofExpr sub | .field sub _ | .arrow sub _ =>
      exprTakesAddrOfLocalGo nm fuel sub
    | .binary _ l r | .index l r =>
      exprTakesAddrOfLocalGo nm fuel l || exprTakesAddrOfLocalGo nm fuel r
    | .ternary c t f =>
      exprTakesAddrOfLocalGo nm fuel c || exprTakesAddrOfLocalGo nm fuel t ||
        exprTakesAddrOfLocalGo nm fuel f
    | .call _ args => listAny (exprTakesAddrOfLocalGo nm fuel) args
    | .callInd callee args =>
      exprTakesAddrOfLocalGo nm fuel callee || listAny (exprTakesAddrOfLocalGo nm fuel) args
    | _ => false

/-- True if expression `e` takes `&nm` (or `&nm.fld...` / `&nm[...]`). -/
def exprTakesAddrOfLocal (nm : String) (e : Expr) : Bool :=
  exprTakesAddrOfLocalGo nm 100000 e

private def lvalTakesAddrOfLocal (nm : String) : LVal → Bool
  | .var _ => false
  | .deref p | .arrow p _ => exprTakesAddrOfLocal nm p
  | .index a i => exprTakesAddrOfLocal nm a || exprTakesAddrOfLocal nm i
  | .dot b _ => lvalTakesAddrOfLocal nm b

private def callTargetsTakeAddr (nm : String) : List CallTarget → Bool
  | [] => false
  | .lval lv :: rest => lvalTakesAddrOfLocal nm lv || callTargetsTakeAddr nm rest
  | _ :: rest => callTargetsTakeAddr nm rest

private def callTargetsShadow (nm : String) : List CallTarget → Bool
  | [] => false
  | .decl _ dnm :: rest => dnm == nm || callTargetsShadow nm rest
  | _ :: rest => callTargetsShadow nm rest

private def stmtsTakeAddrWith (nm : String) (stmtFn : Stmt → Bool) : List Stmt → Bool
  | [] => false
  | s :: rest =>
    match s with
    | .decl _ dnm init =>
      let inInit := match init with
        | .zeroInit => false
        | .expr e => exprTakesAddrOfLocal nm e
      if dnm == nm then inInit else inInit || stmtsTakeAddrWith nm stmtFn rest
    | .callStmt lhs _ args =>
      let inArgs := listAny (exprTakesAddrOfLocal nm) args
      let inLhs := callTargetsTakeAddr nm lhs
      if callTargetsShadow nm lhs then inArgs || inLhs
      else inArgs || inLhs || stmtsTakeAddrWith nm stmtFn rest
    | .callIndStmt lhs callee args =>
      let inCallee := exprTakesAddrOfLocal nm callee
      let inArgs := listAny (exprTakesAddrOfLocal nm) args
      let inLhs := callTargetsTakeAddr nm lhs
      if callTargetsShadow nm lhs then inCallee || inArgs || inLhs
      else inCallee || inArgs || inLhs || stmtsTakeAddrWith nm stmtFn rest
    | _ => stmtFn s || stmtsTakeAddrWith nm stmtFn rest

private def stmtTakesAddrOfLocalGo (nm : String) : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => false
    | .block ss => stmtsTakeAddrWith nm (stmtTakesAddrOfLocalGo nm fuel) ss
    | .decl _ _ .zeroInit => false
    | .decl _ _ (.expr e) => exprTakesAddrOfLocal nm e
    | .assign lv _ rhs => lvalTakesAddrOfLocal nm lv || exprTakesAddrOfLocal nm rhs
    | .incDec lv _ => lvalTakesAddrOfLocal nm lv
    | .callStmt lhs _ args =>
      listAny (exprTakesAddrOfLocal nm) args || callTargetsTakeAddr nm lhs
    | .callIndStmt lhs callee args =>
      exprTakesAddrOfLocal nm callee || listAny (exprTakesAddrOfLocal nm) args ||
        callTargetsTakeAddr nm lhs
    | .ifStmt c t e? =>
      exprTakesAddrOfLocal nm c || stmtTakesAddrOfLocalGo nm fuel t ||
        match e? with | some e => stmtTakesAddrOfLocalGo nm fuel e | none => false
    | .whileStmt c b | .doWhileStmt b c =>
      exprTakesAddrOfLocal nm c || stmtTakesAddrOfLocalGo nm fuel b
    | .forStmt init? cond? step? b =>
      let initList := match init? with
        | none => []
        | some (.block ss) => ss
        | some st => [st]
      let tailStmts : List Stmt :=
        (match cond? with | some c => [.assumeStmt c] | none => []) ++
        (match step? with | some st => [st] | none => []) ++
        [b]
      stmtsTakeAddrWith nm (stmtTakesAddrOfLocalGo nm fuel) (initList ++ tailStmts)
    | .switchStmt sc arms =>
      exprTakesAddrOfLocal nm sc ||
        listAny (fun a => stmtsTakeAddrWith nm (stmtTakesAddrOfLocalGo nm fuel) a.body) arms
    | .retStmt es => listAny (exprTakesAddrOfLocal nm) es
    | .labelStmt _ inner => stmtTakesAddrOfLocalGo nm fuel inner
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ => exprTakesAddrOfLocal nm c

/-- True if single statement `s` takes the address of `nm` (respecting inner shadowing). -/
def stmtTakesAddrOfLocal (nm : String) (s : Stmt) : Bool :=
  stmtTakesAddrOfLocalGo nm 100000 s

/-- True if statement list `ss` takes the address of `nm` before `nm` is shadowed. -/
def stmtsTakeAddrOfLocal (nm : String) (ss : List Stmt) : Bool :=
  stmtsTakeAddrWith nm (stmtTakesAddrOfLocal nm) ss

end

end LeanQbe.T.Frontend.C0
