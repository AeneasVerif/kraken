module

public import LeanQbe.T.Frontend.C0.Syntax
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# SysV LP64 Struct, Union, and Bitfield Layout

Computes deterministic byte sizes, natural alignments, field byte offsets, and little-endian
LSB-first non-straddling bitfield positions matching `gcc`/`clang` under SysV LP64.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

/-- Location of a field within an aggregate (`struct` or `union`). -/
inductive FieldLoc : Type
  | regular (byteOff : Nat) (ty : C0Type) (size : Nat)
  | bitfield (unitByteOff : Nat) (unitBytes : Nat) (localBitOff : Nat) (width : Nat)
      (declaredTy : C0Type)
  deriving Repr, BEq, Inhabited

/-- Resolved layout of a `struct` or `union`. -/
structure AggregateLayout : Type where
  isUnion : Bool
  size : Nat
  align : Nat
  fields : List (String × FieldLoc)
  deriving Repr, BEq, Inhabited

/-- Type & aggregate layout environment for a C0 translation unit. -/
structure LayoutEnv : Type where
  typedefs : Std.HashMap String C0Type := {}
  structs : Std.HashMap String AggregateLayout := {}
  unions : Std.HashMap String AggregateLayout := {}
  deriving Inhabited

def alignUp (n a : Nat) : Nat :=
  if a ≤ 1 then n else ((n + a - 1) / a) * a

/-- Expand `typedefRef` chains with a cycle limit. -/
def resolveType (env : LayoutEnv) : C0Type → Except String C0Type :=
  go 64
where
  go : Nat → C0Type → Except String C0Type
    | 0, t => throw s!"cyclic typedef resolving {repr t}"
    | fuel + 1, .typedefRef nm => do
      match env.typedefs.get? nm with
      | some t' => go fuel t'
      | none => throw s!"unknown typedef '{nm}'"
    | fuel + 1, .ptr elem => do pure (.ptr (← go fuel elem))
    | fuel + 1, .fnPtr ret ps => do
      pure (.fnPtr (← go fuel ret) (← ps.mapM (go fuel)))
    | fuel + 1, .array elem len => do pure (.array (← go fuel elem) len)
    | fuel + 1, .tuple elems => do pure (.tuple (← elems.mapM (go fuel)))
    | _, t => pure t

mutual
  /-- Compute `(sizeof, alignof)` in bytes under SysV LP64.
  Trailing flexible arrays `T[]` contribute `size = 0` and `align = alignof(T)`. -/
  partial def typeSizeAlign (env : LayoutEnv) (ty : C0Type) : Except String (Nat × Nat) := do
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
      let (sz, al) ← typeSizeAlign env elem
      pure (sz * len, al)
    | .array elem none =>
      let (_, al) ← typeSizeAlign env elem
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
      let lay ← layoutAggregate env isUnion fields
      pure (lay.size, lay.align)
    | .tuple _ =>
      throw "tuple types have no C memory layout"
    | .typedefRef nm =>
      throw s!"unresolved typedef '{nm}'"

  /-- Lay out a `struct` or `union` under SysV LP64. -/
  partial def layoutAggregate (env : LayoutEnv) (isUnion : Bool) (fields : List FieldDecl) :
      Except String AggregateLayout := do
    if isUnion then
      let mut maxSize : Nat := 0
      let mut maxAlign : Nat := 1
      let mut outFields : List (String × FieldLoc) := []
      for f in fields do
        let fty ← resolveType env f.ty
        match f.bitWidth with
        | none =>
          let (sz, al) ← typeSizeAlign env fty
          if sz > maxSize then maxSize := sz
          if al > maxAlign then maxAlign := al
          if let some nm := f.name then
            outFields := outFields ++ [(nm, .regular 0 fty sz)]
        | some w =>
          let (unitBytes, al) ← typeSizeAlign env fty
          let unitBits := unitBytes * 8
          if w > unitBits then
            throw s!"bitfield width {w} exceeds base type width {unitBits}"
          if w > 0 then
            let neededBytes := (w + 7) / 8
            if neededBytes > maxSize then maxSize := neededBytes
            if unitBytes > maxSize then maxSize := unitBytes
            if al > maxAlign then maxAlign := al
            if let some nm := f.name then
              outFields := outFields ++ [(nm, .bitfield 0 unitBytes 0 w fty)]
      pure {
        isUnion := true
        size := alignUp maxSize maxAlign
        align := maxAlign
        fields := outFields
      }
    else
      let mut bitCursor : Nat := 0
      let mut maxAlign : Nat := 1
      let mut outFields : List (String × FieldLoc) := []
      let nFields := fields.length
      for idx in [:nFields] do
        let f := fields[idx]!
        let fty ← resolveType env f.ty
        match f.bitWidth with
        | none =>
          match fty with
          | .array _ none =>
            if idx + 1 != nFields then
              throw "flexible array member must be the last field of a struct"
          | _ => pure ()
          let (sz, al) ← typeSizeAlign env fty
          let byteOff := alignUp ((bitCursor + 7) / 8) al
          bitCursor := (byteOff + sz) * 8
          if al > maxAlign then maxAlign := al
          if let some nm := f.name then
            outFields := outFields ++ [(nm, .regular byteOff fty sz)]
        | some w =>
          let (unitBytes, al) ← typeSizeAlign env fty
          let unitBits := unitBytes * 8
          if unitBytes != 1 && unitBytes != 2 && unitBytes != 4 && unitBytes != 8 then
            throw s!"unsupported bitfield storage unit size {unitBytes}"
          if w > unitBits then
            throw s!"bitfield width {w} exceeds base type width {unitBits}"
          if w == 0 then
            bitCursor := alignUp bitCursor unitBits
          else
            let unitStart := (bitCursor / unitBits) * unitBits
            let placedBit :=
              if bitCursor + w ≤ unitStart + unitBits then bitCursor
              else alignUp bitCursor unitBits
            let unitByteOff := (placedBit / unitBits) * unitBytes
            let localBitOff := placedBit % unitBits
            bitCursor := placedBit + w
            if al > maxAlign then maxAlign := al
            if let some nm := f.name then
              outFields := outFields ++ [(nm, .bitfield unitByteOff unitBytes localBitOff w fty)]
      let rawBytes := (bitCursor + 7) / 8
      let totalSize := alignUp rawBytes maxAlign
      pure { isUnion := false, size := totalSize, align := maxAlign, fields := outFields }
end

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

def isNullPtrConst : Expr → Bool
  | .null | .intLit 0 _ _ => true
  | .cast (.ptr .void) e => isNullPtrConst e
  | _ => false

private def isArithType : C0Type → Bool
  | .bool | .int _ _ | .f64 => true
  | _ => false

def condResultType (env : LayoutEnv) (t1 t2 : C0Type) (e1 e2 : Expr) : Except String C0Type := do
  let r1 ← resolveType env t1
  let r2 ← resolveType env t2
  if isArithType r1 && isArithType r2 then
    usualArithType r1 r2
  else
    match r1, r2 with
    | .ptr p1, .ptr p2 => pure (if p1 == .void then .ptr p2 else .ptr p1)
    | .fnPtr ret1 ps1, .fnPtr ret2 ps2 =>
      if ret1 == ret2 && ps1 == ps2 then pure (.fnPtr ret1 ps1)
      else throw s!"incompatible '?:' function-pointer types {repr r1}, {repr r2}"
    | .ptr .void, .fnPtr ret ps =>
      if isNullPtrConst e1 then pure (.fnPtr ret ps)
      else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
    | .fnPtr ret ps, .ptr .void =>
      if isNullPtrConst e2 then pure (.fnPtr ret ps)
      else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
    | .ptr _, _ | .fnPtr _ _, _ =>
      if isNullPtrConst e2 then pure r1
      else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
    | _, .ptr _ | _, .fnPtr _ _ =>
      if isNullPtrConst e1 then pure r2
      else throw s!"incompatible '?:' types {repr r1}, {repr r2}"
    | _, _ => if r1 == r2 then pure r1 else throw s!"incompatible '?:' types {repr r1}, {repr r2}"

partial def inferExprType (env : LayoutEnv) (lookupVar : String → Except String C0Type)
    (lookupFnRet : String → Except String C0Type) (e : Expr)
    (decayArray : Bool := true) (forSizeof : Bool := false)
    (isFnSym : String → Bool := fun _ => false) : Except String C0Type := do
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
  | .unary .pos sub | .unary .neg sub | .unary .bitnot sub =>
    let t ← inferExprType env lookupVar lookupFnRet sub true forSizeof isFnSym
    pure (if t == .f64 then .f64 else intPromote t)
  | .unary .lognot _ => pure (if forSizeof then .i32 else .bool)
  | .unary .deref p =>
    let pt ← resolveType env (← inferExprType env lookupVar lookupFnRet p true forSizeof isFnSym)
    match pt with
    | .ptr elem => pure (maybeDecay (← resolveType env elem))
    | .fnPtr ret ps => pure (.fnPtr ret ps)
    | t => throw s!"cannot dereference {repr t}"
  | .unary .addrOf sub =>
    match sub with
    | .var nm =>
      if isFnSym nm then resolveType env (← lookupVar nm)
      else pure (.ptr (← inferExprType env lookupVar lookupFnRet sub false forSizeof isFnSym))
    | _ => pure (.ptr (← inferExprType env lookupVar lookupFnRet sub false forSizeof isFnSym))
  | .binary op a b =>
    match op with
    | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor =>
      pure (if forSizeof then .i32 else .bool)
    | .shl | .shr =>
      pure (intPromote (← inferExprType env lookupVar lookupFnRet a true forSizeof isFnSym))
    | .add =>
      let ta ← resolveType env (← inferExprType env lookupVar lookupFnRet a true forSizeof isFnSym)
      let tb ← resolveType env (← inferExprType env lookupVar lookupFnRet b true forSizeof isFnSym)
      match ta, tb with
      | .ptr _, _ => pure ta | _, .ptr _ => pure tb
      | _, _ => usualArithType ta tb
    | .sub =>
      let ta ← resolveType env (← inferExprType env lookupVar lookupFnRet a true forSizeof isFnSym)
      let tb ← resolveType env (← inferExprType env lookupVar lookupFnRet b true forSizeof isFnSym)
      match ta, tb with
      | .ptr _, .ptr _ => pure .i64 | .ptr _, _ => pure ta
      | _, _ => usualArithType ta tb
    | _ =>
      let ta ← resolveType env (← inferExprType env lookupVar lookupFnRet a true forSizeof isFnSym)
      let tb ← resolveType env (← inferExprType env lookupVar lookupFnRet b true forSizeof isFnSym)
      usualArithType ta tb
  | .ternary _ t f =>
    let tt ← inferExprType env lookupVar lookupFnRet t true forSizeof isFnSym
    let ft ← inferExprType env lookupVar lookupFnRet f true forSizeof isFnSym
    condResultType env tt ft t f
  | .field b fld =>
    let tb ← inferExprType env lookupVar lookupFnRet b false forSizeof isFnSym
    fieldRes tb fld
  | .arrow p fld =>
    let pt ← resolveType env (← inferExprType env lookupVar lookupFnRet p true forSizeof isFnSym)
    match pt with
    | .ptr agg => fieldRes agg fld
    | t => throw s!"'->' on non-pointer {repr t}"
  | .index a _ =>
    let aty ← resolveType env (← inferExprType env lookupVar lookupFnRet a true forSizeof isFnSym)
    match aty with
    | .ptr elem | .array elem _ => pure (maybeDecay (← resolveType env elem))
    | t => throw s!"index on non-pointer {repr t}"
  | .call fn _ =>
    match fn with
    | "c0_rotl32" | "c0_rotr32" | "c0_clz32" | "c0_ctz32" | "c0_popcnt32" => pure .u32
    | "c0_rotl64" | "c0_rotr64" | "c0_clz64" | "c0_ctz64" | "c0_popcnt64"
    | "c0_f64_to_bits" | "c0_f64_to_u64_sat" => pure .u64
    | "c0_bits_to_f64" | "c0_f64_abs" | "c0_f64_sqrt" | "c0_f64_fma"
    | "c0_f64_min" | "c0_f64_max" | "c0_v4f64_hsum" | "c0_v8f64_hsum" => pure .f64
    | "c0_v4f64_zero" | "c0_v4f64_splat" | "c0_v4f64_loadu" | "c0_v4f64_loadu_f32"
    | "c0_v4f64_add" | "c0_v4f64_sub" | "c0_v4f64_mul"
    | "c0_v4f64_fma" | "c0_v4f64_abs" => pure .v4f64
    | "c0_v8f64_zero" | "c0_v8f64_splat" | "c0_v8f64_loadu"
    | "c0_v8f64_add" | "c0_v8f64_sub" | "c0_v8f64_mul"
    | "c0_v8f64_fma" | "c0_v8f64_abs" => pure .v8f64
    | "c0_v4f64_storeu" | "c0_v8f64_storeu" => pure .void
    | "c0_prefetch0" | "c0_prefetch1" => pure .void
    | _ => resolveType env (← lookupFnRet fn)
  | .callInd callee _ =>
    let ct ← inferExprType env lookupVar lookupFnRet callee true forSizeof isFnSym
    match ← resolveType env ct with
    | .fnPtr ret _ => resolveType env ret
    | t => throw s!"cannot call non-function-pointer value of type {repr t}"

/-- Resolved inline `static const` lookup table metadata and canonical entry values. -/
structure ResolvedConstTable : Type where
  name : String
  elemTy : C0Type
  elemBits : Nat
  signed : Bool
  isBool : Bool
  vals : List Nat
  deriving Repr, BEq, Inhabited

/-- Statically evaluate an integer constant expression in the given `LayoutEnv`,
enum/const map, and extra non-scalar variable type map (e.g. for `sizeof(tbl)`). -/
partial def evalConstIntExprWithVars (env : LayoutEnv) (consts : Std.HashMap String Int := {})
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
partial def evalConstIntExpr (env : LayoutEnv) (consts : Std.HashMap String Int := {}) :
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

/-- Build a `LayoutEnv` from all `typedef`, `struct`/`union`, and `enum` declarations
in a `TranslationUnit`, checking top-level `static const` tables and `_Static_assert`s. -/
def buildLayoutEnv (tu : TranslationUnit) (allowRodata : Bool := false) :
    Except String LayoutEnv := do
  let mut env : LayoutEnv := {}
  let mut constMap : Std.HashMap String Int := {}
  let mut tblMap : Std.HashMap String ResolvedConstTable := {}
  let mut csTyMap : Std.HashMap String C0Type := {}
  for d in tu.decls do
    match d with
    | .typedef nm ty =>
      env := { env with typedefs := env.typedefs.insert nm ty }
    | .structDef sd =>
      let lay ← layoutAggregate env sd.isUnion sd.fields
      if sd.isUnion then
        env := { env with unions := env.unions.insert sd.name lay }
      else
        env := { env with structs := env.structs.insert sd.name lay }
    | .enumConsts items =>
      for (nm, v) in items do
        constMap := constMap.insert nm v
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
        csTyMap := csTyMap.insert td.name cty
      else
        let r ← resolveConstTable env constMap td allowRodata
        tblMap := tblMap.insert td.name r
    | .constStruct sd =>
      if constMap.contains sd.name || tblMap.contains sd.name || csTyMap.contains sd.name then
        throw s!"duplicate top-level constant '{sd.name}'"
      let cty ← resolveConstStructTy env constMap sd
      csTyMap := csTyMap.insert sd.name cty
    | .staticAssert cond msg =>
      let tblTy? := fun nm =>
        match tblMap.get? nm with
        | some t => some (C0Type.array t.elemTy (some t.vals.length))
        | none => csTyMap.get? nm
      let res ← evalConstIntExprWithVars env constMap tblTy? cond
      if res == 0 then
        throw s!"static assertion failed: \"{msg}\""
    | _ => pure ()
  pure env

/-- Collect all resolved `static const` tables in a `TranslationUnit` in order. -/
def buildConstTables (env : LayoutEnv) (tu : TranslationUnit) (allowRodata : Bool := false) :
    Except String (List ResolvedConstTable) := do
  let mut constMap : Std.HashMap String Int := {}
  let mut seen : Std.HashSet String := {}
  let mut out : List ResolvedConstTable := []
  for d in tu.decls do
    match d with
    | .enumConsts items =>
      for (nm, v) in items do
        constMap := constMap.insert nm v
    | .constTable td =>
      if constMap.contains td.name || seen.contains td.name then
        throw s!"duplicate top-level constant '{td.name}'"
      if ← isConstStructElemTy env td.elemTy then
        seen := seen.insert td.name
      else
        let r ← resolveConstTable env constMap td allowRodata
        seen := seen.insert td.name
        out := out ++ [r]
    | .constStruct sd =>
      if constMap.contains sd.name || seen.contains sd.name then
        throw s!"duplicate top-level constant '{sd.name}'"
      seen := seen.insert sd.name
    | _ => pure ()
  pure out

def setUnion (a b : Std.HashSet String) : Std.HashSet String :=
  b.fold (fun acc x => acc.insert x) a

def lvalMutatedLocal : LVal → Option String
  | .var x => some x
  | .dot b _ => lvalMutatedLocal b
  | _ => none

partial def stmtHasBreak : Stmt → Bool
  | .breakStmt => true
  | .block ss => ss.any stmtHasBreak
  | .ifStmt _ t e? => stmtHasBreak t || (e?.map stmtHasBreak |>.getD false)
  | .labelStmt _ s => stmtHasBreak s
  | _ => false

partial def stmtHasContinue : Stmt → Bool
  | .continueStmt => true
  | .block ss => ss.any stmtHasContinue
  | .ifStmt _ t e? => stmtHasContinue t || (e?.map stmtHasContinue |>.getD false)
  | .switchStmt _ arms => arms.any (fun a => a.body.any stmtHasContinue)
  | .labelStmt _ s => stmtHasContinue s
  | _ => false

partial def stmtHasAnyLabel : Stmt → Bool
  | .labelStmt _ _ => true
  | .block ss => ss.any stmtHasAnyLabel
  | .ifStmt _ t e? => stmtHasAnyLabel t || (e?.map stmtHasAnyLabel |>.getD false)
  | _ => false

partial def stmtHasGoto (lbl : String) : Stmt → Bool
  | .gotoStmt l => l == lbl
  | .block ss => ss.any (stmtHasGoto lbl)
  | .ifStmt _ t e? => stmtHasGoto lbl t || (e?.map (stmtHasGoto lbl) |>.getD false)
  | .whileStmt _ b | .doWhileStmt b _ | .forStmt _ _ _ b => stmtHasGoto lbl b
  | .switchStmt _ arms => arms.any (fun a => a.body.any (stmtHasGoto lbl))
  | .labelStmt _ s => stmtHasGoto lbl s
  | _ => false

private def isConstTrueExpr : Expr → Bool
  | .boolLit true => true
  | .intLit v _ _ => v != 0
  | _ => false

mutual
  partial def stmtBlockFallThrough (ss : List Stmt) : Bool :=
    ss.foldl (fun reach st =>
      match st with
      | .labelStmt _ inner => stmtMayFallThrough inner
      | _ => reach && stmtMayFallThrough st) true

  partial def stmtMayFallThrough : Stmt → Bool
    | .retStmt _ | .breakStmt | .continueStmt | .gotoStmt _ => false
    | .ifStmt _ t (some e) => stmtMayFallThrough t || stmtMayFallThrough e
    | .ifStmt _ _ none => true
    | .whileStmt cond b => !(isConstTrueExpr cond && !stmtHasBreak b)
    | .forStmt _ none _ b => stmtHasBreak b
    | .switchStmt _ arms =>
      if !(arms.any (·.hasDefault)) || arms.any (fun a => a.body.any stmtHasBreak) then true
      else match arms.getLast? with
        | some last => stmtBlockFallThrough last.body
        | none => true
    | .block ss => stmtBlockFallThrough ss
    | .labelStmt _ s => stmtMayFallThrough s
    | _ => true
end

partial def stmtAlwaysExitsLoop (inNestedBreakScope : Bool) : Stmt → Bool
  | .retStmt _ => true
  | .breakStmt => !inNestedBreakScope
  | .ifStmt _ t (some e) =>
    stmtAlwaysExitsLoop inNestedBreakScope t && stmtAlwaysExitsLoop inNestedBreakScope e
  | .labelStmt _ s => stmtAlwaysExitsLoop inNestedBreakScope s
  | .block ss =>
    let rec go : List Stmt → Bool
      | [] => false
      | st :: rest =>
        if stmtAlwaysExitsLoop inNestedBreakScope st && !(rest.any stmtHasAnyLabel) then true
        else go rest
    go ss
  | _ => false

partial def stmtMutatedLocals (onlyBackEdge inNestedBreakScope : Bool) (s : Stmt) :
    Std.HashSet String :=
  if onlyBackEdge && !stmtHasContinue s && stmtAlwaysExitsLoop inNestedBreakScope s then {} else
  match s with
  | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .decl _ _ _
  | .retStmt _ | .assumeStmt _ | .checkStmt _ _ | .assertStmt _ _
  | .staticAssertStmt _ _ => {}
  | .assign lv _ _ | .incDec lv _ =>
    match lvalMutatedLocal lv with | some x => ({} : Std.HashSet String).insert x | none => {}
  | .callStmt lhs _ _ | .callIndStmt lhs _ _ =>
    lhs.foldl (fun acc tgt =>
      match tgt with
      | .lval lv => match lvalMutatedLocal lv with | some x => acc.insert x | none => acc
      | .decl _ _ | .discard => acc) {}
  | .ifStmt _ t e? =>
    setUnion (stmtMutatedLocals onlyBackEdge inNestedBreakScope t)
      (e?.map (stmtMutatedLocals onlyBackEdge inNestedBreakScope) |>.getD {})
  | .whileStmt _ b | .doWhileStmt b _ => stmtMutatedLocals onlyBackEdge true b
  | .forStmt init? _ step? b =>
    let mi := init?.map (stmtMutatedLocals onlyBackEdge true) |>.getD {}
    let ms := step?.map (stmtMutatedLocals onlyBackEdge true) |>.getD {}
    setUnion mi (setUnion ms (stmtMutatedLocals onlyBackEdge true b))
  | .switchStmt _ arms =>
    arms.foldl (fun acc a =>
      a.body.foldl (fun acc' st => setUnion acc' (stmtMutatedLocals onlyBackEdge true st)) acc) {}
  | .block ss =>
    let rec go (acc : Std.HashSet String) : List Stmt → Std.HashSet String
      | [] => acc
      | st :: rest =>
        let acc' := setUnion acc (stmtMutatedLocals onlyBackEdge inNestedBreakScope st)
        if onlyBackEdge && !stmtHasContinue st && stmtAlwaysExitsLoop inNestedBreakScope st &&
           !(rest.any stmtHasAnyLabel) then acc'
        else go acc' rest
    go {} ss
  | .labelStmt _ st => stmtMutatedLocals onlyBackEdge inNestedBreakScope st

/-- Pack a list of `w`-bit values into a single 64-bit word (entry `k` at bit offset `k * w`). -/
@[expose] def packBvList (w : Nat) (vals : List (BitVec w)) : BitVec 64 :=
  (vals.zipIdx).foldl (fun acc (v, k) => acc ||| (v.setWidth 64 <<< (k * w))) 0#64

/-- Pack canonical natural-number table entries into a 64-bit word (`w` bits per entry). -/
@[expose] def packBvListNat (w : Nat) (vals : List Nat) : BitVec 64 :=
  packBvList w (vals.map (BitVec.ofNat w))

/-- Validate that a stack array type has explicit positive constant lengths on all dimensions. -/
partial def validateFixedArrayDims (env : LayoutEnv) (ty : C0Type) : Except String Unit := do
  match ← resolveType env ty with
  | .array elem (some n) =>
    if n == 0 then throw "zero-length stack array is not supported"
    validateFixedArrayDims env elem
  | .array _ none => throw "incomplete stack array without explicit length is not supported"
  | .void => throw "array element type cannot be 'void'"
  | _ => pure ()

/-- True if aggregate `ty` cannot live in a single packed integer SSA register (`size ∉ {1,2,4,8}`
or recursively contains a fixed array, `f64`, or non-register sub-aggregate). -/
partial def aggregateNeedsStackMem (env : LayoutEnv) (ty : C0Type)
    (fuel : Nat := 32) : Except String Bool := do
  if fuel == 0 then return true
  let rty ← resolveType env ty
  let lay ← getAggregateLayout env rty
  if lay.size != 1 && lay.size != 2 && lay.size != 4 && lay.size != 8 then
    return true
  for (_, loc) in lay.fields do
    match loc with
    | .regular _ fty _ =>
      let rf ← resolveType env fty
      match rf with
      | .array _ _ | .f64 => return true
      | .structRef _ | .unionRef _ | .anonAggregate _ _ =>
        if ← aggregateNeedsStackMem env rf (fuel - 1) then return true
      | _ => pure ()
    | .bitfield _ _ _ _ _ => pure ()
  return false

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

private partial def addrTargetRootsAtVar (nm : String) : Expr → Bool
  | .var x => x == nm
  | .field b _ => addrTargetRootsAtVar nm b
  | .index a _ => addrTargetRootsAtVar nm a
  | _ => false

/-- True if expression `e` takes `&nm` (or `&nm.fld...` / `&nm[...]`). -/
partial def exprTakesAddrOfLocal (nm : String) : Expr → Bool
  | .unary .addrOf sub => addrTargetRootsAtVar nm sub || exprTakesAddrOfLocal nm sub
  | .unary _ sub | .cast _ sub | .sizeofExpr sub | .field sub _ | .arrow sub _ =>
    exprTakesAddrOfLocal nm sub
  | .binary _ l r | .index l r => exprTakesAddrOfLocal nm l || exprTakesAddrOfLocal nm r
  | .ternary c t f =>
    exprTakesAddrOfLocal nm c || exprTakesAddrOfLocal nm t || exprTakesAddrOfLocal nm f
  | .call _ args => args.any (exprTakesAddrOfLocal nm)
  | .callInd callee args => exprTakesAddrOfLocal nm callee || args.any (exprTakesAddrOfLocal nm)
  | _ => false

private partial def lvalTakesAddrOfLocal (nm : String) : LVal → Bool
  | .var _ => false
  | .deref p | .arrow p _ => exprTakesAddrOfLocal nm p
  | .index a i => exprTakesAddrOfLocal nm a || exprTakesAddrOfLocal nm i
  | .dot b _ => lvalTakesAddrOfLocal nm b

mutual
  /-- True if statement list `ss` takes the address of `nm` before `nm` is shadowed. -/
  partial def stmtsTakeAddrOfLocal (nm : String) : List Stmt → Bool
    | [] => false
    | s :: rest =>
      match s with
      | .decl _ dnm init =>
        let inInit := match init with
          | .zeroInit => false
          | .expr e => exprTakesAddrOfLocal nm e
        if dnm == nm then inInit else inInit || stmtsTakeAddrOfLocal nm rest
      | .callStmt lhs _ args =>
        let inArgs := args.any (exprTakesAddrOfLocal nm)
        let inLhs := lhs.any fun
          | .lval lv => lvalTakesAddrOfLocal nm lv
          | _ => false
        let shadows := lhs.any fun
          | .decl _ dnm => dnm == nm
          | _ => false
        if shadows then inArgs || inLhs
        else inArgs || inLhs || stmtsTakeAddrOfLocal nm rest
      | .callIndStmt lhs callee args =>
        let inCallee := exprTakesAddrOfLocal nm callee
        let inArgs := args.any (exprTakesAddrOfLocal nm)
        let inLhs := lhs.any fun
          | .lval lv => lvalTakesAddrOfLocal nm lv
          | _ => false
        let shadows := lhs.any fun
          | .decl _ dnm => dnm == nm
          | _ => false
        if shadows then inCallee || inArgs || inLhs
        else inCallee || inArgs || inLhs || stmtsTakeAddrOfLocal nm rest
      | _ => stmtTakesAddrOfLocal nm s || stmtsTakeAddrOfLocal nm rest

  /-- True if single statement `s` takes the address of `nm` (respecting inner shadowing). -/
  partial def stmtTakesAddrOfLocal (nm : String) : Stmt → Bool
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => false
    | .block ss => stmtsTakeAddrOfLocal nm ss
    | .decl _ _ .zeroInit => false
    | .decl _ _ (.expr e) => exprTakesAddrOfLocal nm e
    | .assign lv _ rhs => lvalTakesAddrOfLocal nm lv || exprTakesAddrOfLocal nm rhs
    | .incDec lv _ => lvalTakesAddrOfLocal nm lv
    | .callStmt lhs _ args =>
      args.any (exprTakesAddrOfLocal nm) || lhs.any fun
        | .lval lv => lvalTakesAddrOfLocal nm lv
        | _ => false
    | .callIndStmt lhs callee args =>
      exprTakesAddrOfLocal nm callee || args.any (exprTakesAddrOfLocal nm) || lhs.any fun
        | .lval lv => lvalTakesAddrOfLocal nm lv
        | _ => false
    | .ifStmt c t e? =>
      exprTakesAddrOfLocal nm c || stmtTakesAddrOfLocal nm t ||
        (e?.map (stmtTakesAddrOfLocal nm) |>.getD false)
    | .whileStmt c b | .doWhileStmt b c =>
      exprTakesAddrOfLocal nm c || stmtTakesAddrOfLocal nm b
    | .forStmt init? cond? step? b =>
      let initList := match init? with
        | none => []
        | some (.block ss) => ss
        | some st => [st]
      let tailStmts : List Stmt :=
        (match cond? with | some c => [.assumeStmt c] | none => []) ++
        (match step? with | some st => [st] | none => []) ++
        [b]
      stmtsTakeAddrOfLocal nm (initList ++ tailStmts)
    | .switchStmt sc arms =>
      exprTakesAddrOfLocal nm sc || arms.any fun a => stmtsTakeAddrOfLocal nm a.body
    | .retStmt es => es.any (exprTakesAddrOfLocal nm)
    | .labelStmt _ inner => stmtTakesAddrOfLocal nm inner
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ => exprTakesAddrOfLocal nm c
end

end LeanQbe.T.Frontend.C0
