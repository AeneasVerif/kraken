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
# Unified Compile-Time Constant Evaluator (`LeanQbe.T.Frontend.C0.Cpp.ConstEval`)

Pure (non-`meta`) compile-time evaluator shared by `ParseBase`, `TemplateMangle`,
`TemplateDeduce`, and `MonoTemplates`:
* Exact `SOUND-P0-9` (`S3-31`/`S3-34`) integer arithmetic, signed `Int.fdiv` right-shift,
  unsigned width wrapping, and typed constant normalization.
* SysV LP64 `sizeof(T)`, `alignof(T)`, and `offsetof(T, fld)` delegated directly to
  `C0.Layout.typeSizeAlign` / `fieldByteOffset` / `layoutAggregate`.
* Bounded-fuel (`fuel := 2048`) `constexpr` function evaluation supporting branches,
  `if constexpr`, `while`/`do`/`for` loops, `switch`, casts, and recursion.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.C0.Cpp

open LeanQbe.T.Frontend.C0

/-- Stored `constexpr` function entry for compile-time evaluation. -/
public structure ConstEvalFn : Type where
  name : String
  curNs : List String := []
  retTy : QualType
  params : List ParamDecl
  body : List CppStmt
  deriving Inhabited

/-- Environment for compile-time constant expression evaluation. -/
public structure ConstEvalEnv : Type where
  consts : Std.HashMap String Int := {}
  constTys : Std.HashMap String QualType := {}
  fns : Std.HashMap String ConstEvalFn := {}
  fnOverloads : Std.HashMap String (List ConstEvalFn) := {}
  layoutEnv : LayoutEnv := {}
  typeAliases : Std.HashMap String QualType := {}
  enumBases : Std.HashMap String QualType := {}
  scopedEnums : Std.HashSet String := {}
  realFnPtr : Bool := true
  deriving Inhabited

/-- Scope-aware hooks backing unified compile-time constant expression evaluation across
`ConstEvalEnv` (post-resolution ASTs) and `Mangle`/`Cxx17Sugar` (`SymbolTable` scopes). -/
public structure ConstEvalScope : Type where
  layoutEnv : LayoutEnv := {}
  resolveAlias : QualType → QualType := id
  lookupEnumBase : List String → Option QualType := fun _ => none
  resolveAggRef? : List String → Option C0Type := fun _ => none
  resolveAliasIn? : Option (Option (List String) → QualType → QualType) := none
  lookupEnumBaseIn? : Option (Option (List String) → List String → Bool → Option QualType) := none
  resolveAggRefIn? : Option (Option (List String) → List String → Bool → Option C0Type) := none
  isScopedEnum : List String → Bool := fun _ => false
  isScopedEnumIn? : Option (Option (List String) → List String → Bool → Bool) := none
  resolveType : Option (List String) → QualType → Except String QualType :=
    fun _ qt => pure qt
  lookupConst : Option (List String) → List String → Bool → Bool →
    Except String (Option (Option QualType × Int)) := fun _ _ _ _ => pure none
  lookupSizeofSym? : Option (List String) → List String → Bool → Option QualType :=
    fun _ _ _ => none
  lookupFn : Option (List String) → List String → Bool → Option ConstEvalFn :=
    fun _ _ _ => none
  lookupFns? : Option (Option (List String) → List String → Bool → List ConstEvalFn) := none
  extraIntLocals : Std.HashMap String Int := {}
  shadowedConsts : Std.HashSet String := {}
  localTys : Std.HashMap String QualType := {}
  refAsPtr : Bool := false
  allowFnCalls : Bool := true
  checkQualLocals : Bool := false
  realFnPtr : Bool := true

public def ConstEvalScope.resolveAliasAt (sc : ConstEvalScope) (fnNs? : Option (List String))
    (qt : QualType) : QualType :=
  match sc.resolveAliasIn? with
  | some f => f fnNs? qt
  | none => sc.resolveAlias qt

public def ConstEvalScope.lookupEnumBaseAt (sc : ConstEvalScope) (fnNs? : Option (List String))
    (p : List String) (isG : Bool) : Option QualType :=
  match sc.lookupEnumBaseIn? with
  | some f => f fnNs? p isG
  | none => sc.lookupEnumBase p

public def ConstEvalScope.resolveAggRefAt (sc : ConstEvalScope) (fnNs? : Option (List String))
    (p : List String) (isG : Bool) : Option C0Type :=
  match sc.resolveAggRefIn? with
  | some f => f fnNs? p isG
  | none => sc.resolveAggRef? p

public def ConstEvalScope.isScopedEnumAt (sc : ConstEvalScope) (fnNs? : Option (List String))
    (p : List String) (isG : Bool) : Bool :=
  match sc.isScopedEnumIn? with
  | some f => f fnNs? p isG
  | none => sc.isScopedEnum p

def ConstEvalScope.lookupFnCandidates (sc : ConstEvalScope) (fnNs? : Option (List String))
    (p : List String) (isG : Bool) : List ConstEvalFn :=
  match sc.lookupFns? with
  | some f => f fnNs? p isG
  | none => match sc.lookupFn fnNs? p isG with
    | some ent => [ent]
    | none => []

/-- Convert a typed `ConstInt` back into a `QualType` (`bool` or `.int signed bits`). -/
public def qualTypeOfConstInt (c : ConstInt) : QualType :=
  if c.isBool then QualType.plain .bool
  else QualType.plain (.int c.signed c.bits)

/-- Wrap a surviving `if constexpr` branch statement so branch-local declarations stay scoped
without introducing extra blocks around existing blocks or `.empty`. -/
public def wrapScopedBranch : CppStmt → CppStmt
  | .block ss => .block ss
  | .empty => .empty
  | single => .block [single]

/-- Resolve type aliases stored in `env.typeAliases` with bounded fuel. -/
public partial def resolveConstAlias (env : ConstEvalEnv) (qt : QualType) (fuel : Nat := 32)
    : QualType :=
  if fuel == 0 then qt
  else
    let mergeC (c : Bool) (t : QualType) : QualType :=
      if t.isAnyRef then t else { t with isConst := c || t.isConst }
    match qt.ty with
    | .named path _ =>
      let keys := [manglePath path, String.intercalate "::" path] ++
        (match path with | [s] => [s] | _ => [])
      match keys.findSome? env.typeAliases.get? with
      | some sub =>
        let merged := mergeC qt.isConst sub
        if merged == qt then qt else resolveConstAlias env merged (fuel - 1)
      | none => qt
    | _ => qt

/-- Lookup the integer underlying type of an enum in `env.enumBases`. -/
public def lookupConstEnumBase? (env : ConstEvalEnv) (path : List String) : Option QualType :=
  let keys := [manglePath path, String.intercalate "::" path] ++
    (match path with | [s] => [s] | _ => [])
  keys.findSome? env.enumBases.get?

/-- Normalize integer constant `v` to the width and signedness of `qt` given alias & enum
hooks. -/
public partial def normalizeConstForTyCore (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType) (qt : QualType) (v : Int)
    (lookupEnumBaseG? : Option (List String → Bool → Option QualType) := none)
    (realFnPtr : Bool := true) : Int :=
  let rqt := resolveAlias qt
  let getEB (p : List String) (g : Bool) : Option QualType :=
    match lookupEnumBaseG? with
    | some f => f p g
    | none => lookupEnumBase p
  match rqt.ty with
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
  | .fnPtr _ _ =>
    let m : Int := Int.ofNat (2 ^ (if realFnPtr then 64 else 32))
    let r := v % m
    if r < 0 then r + m else r
  | .enumTag path isG | .named path isG =>
    match getEB path isG with
    | some bty => normalizeConstForTyCore resolveAlias lookupEnumBase bty v lookupEnumBaseG?
        realFnPtr
    | none => v
  | _ => v

/-- Check that constant value `v` fits in NTTP type `qt` without narrowing or overflow
(ISO C++17 `[temp.arg.nontype]/2` / `[expr.const]/4`, Audit R93 `P0-11`). -/
public partial def checkNttpRangeCore (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType) (qt : QualType) (v : Int)
    (lookupEnumBaseG? : Option (List String → Bool → Option QualType) := none) :
    Except String Int := do
  let rqt := resolveAlias qt
  let getEB (p : List String) (g : Bool) : Option QualType :=
    match lookupEnumBaseG? with
    | some f => f p g
    | none => lookupEnumBase p
  match rqt.ty with
  | .bool =>
    if v != 0 && v != 1 then
      throw s!"non-type template argument {v} narrows to 'bool' (expected 0 or 1)"
    pure v
  | .int isSigned w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then
      if isSigned then
        let minV : Int := -(Int.ofNat (2 ^ (w - 1)))
        let maxV : Int := Int.ofNat (2 ^ (w - 1)) - 1
        if v < minV || v > maxV then
          throw s!"non-type template argument {v} overflows signed i{w} [{minV}, {maxV}]"
      else
        let maxV : Int := Int.ofNat (2 ^ w) - 1
        if v < 0 || v > maxV then
          throw s!"non-type template argument {v} overflows unsigned u{w} [0, {maxV}]"
    pure v
  | .enumTag path isG | .named path isG =>
    match getEB path isG with
    | some bty => checkNttpRangeCore resolveAlias lookupEnumBase bty v lookupEnumBaseG?
    | none => pure v
  | _ => pure v

/-- Extract `(canonicalEnumKey, isScoped)` if `qt` resolves to an enumeration type under `scope`. -/
public def enumIdentityOfQualType (scope : ConstEvalScope) (fnNs? : Option (List String))
    (qt : QualType) : Option (String × Bool) :=
  let rqt := scope.resolveAliasAt fnNs? ((scope.resolveType fnNs? qt).toOption.getD qt)
  match rqt.ty with
  | .enumTag p g =>
    some (manglePath p, scope.isScopedEnumAt fnNs? p g)
  | .named p g =>
    if (scope.lookupEnumBaseAt fnNs? p g).isSome then
      some (manglePath p, scope.isScopedEnumAt fnNs? p g)
    else none
  | _ => none

/-- Verify enum-type compatibility between NTTP parameter `paramEnum?` and argument `argEnum?`
(Audit R93 `P0-11`):
- Scoped enum NTTP requires exact same canonical scoped enum type.
- Unscoped enum NTTP rejects mismatched explicit enum types.
- Integral/`bool` NTTP rejects scoped enums. -/
public def checkNttpEnumCompat (paramEnum? argEnum? : Option (String × Bool)) : Except String Unit
    :=
  match paramEnum?, argEnum? with
  | some (pCanon, true), some (aCanon, true) =>
    if pCanon != aCanon then
      throw s!"non-type template argument of enum '{aCanon}' does not match scoped enum '{pCanon}'"
    else pure ()
  | some (pCanon, true), some (aCanon, false) =>
    throw s!"non-type template argument of enum '{aCanon}' does not match scoped enum '{pCanon}'"
  | some (pCanon, true), none =>
    throw (s!"cannot implicitly convert integer to scoped enum " ++
      s!"non-type template parameter '{pCanon}'")
  | some (pCanon, false), some (aCanon, _) =>
    if pCanon != aCanon then
      throw s!"non-type template argument of enum '{aCanon}' does not match enum '{pCanon}'"
    else pure ()
  | some (_, false), none => pure ()
  | none, some (aCanon, true) =>
    throw s!"cannot convert scoped enum '{aCanon}' to integral non-type template parameter"
  | none, some (_, false) | none, none => pure ()

/-- Normalize integer constant `v` to the width and signedness of `qt` under `env`. -/
def normalizeConstForTy (env : ConstEvalEnv) (qt : QualType) (v : Int) : Int :=
  normalizeConstForTyCore (resolveConstAlias env) (lookupConstEnumBase? env) qt v none env.realFnPtr

/-- Construct a typed literal/cast expression for constant `v` given alias & enum hooks. -/
public partial def mkTypedConstExprCore (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType) (qt : QualType) (v : Int)
    (lookupEnumBaseG? : Option (List String → Bool → Option QualType) := none) : CppExpr :=
  let rqt := resolveAlias qt
  let getEB (p : List String) (g : Bool) : Option QualType :=
    match lookupEnumBaseG? with
    | some f => f p g
    | none => lookupEnumBase p
  let nv := normalizeConstForTyCore resolveAlias lookupEnumBase rqt v lookupEnumBaseG?
  let mkFallbackLit (x : Int) : CppExpr :=
    if x < 0 then .intLit x .ll true
    else if x > 2147483647 then .intLit x .ull true
    else .intLit x .none true
  match rqt.ty with
  | .bool => .boolLit (nv != 0)
  | .int false 64 => .intLit nv .ull true
  | .int true 64 => .intLit nv .ll true
  | .int false 32 => .intLit nv .u true
  | .int true 32 => .intLit nv .none true
  | .int s w =>
    if w == 8 || w == 16 then
      .cast (QualType.plain (.int s w)) (.intLit nv .none true)
    else .intLit nv .none true
  | .enumTag path isG =>
    let lit := match getEB path isG with
      | some bty => mkTypedConstExprCore resolveAlias lookupEnumBase bty nv lookupEnumBaseG?
      | none => mkFallbackLit nv
    .cast { ty := .enumTag path isG, isConst := false } lit
  | .named path isG =>
    match getEB path isG with
    | some bty =>
      let lit := mkTypedConstExprCore resolveAlias lookupEnumBase bty nv lookupEnumBaseG?
      .cast { ty := .named path isG, isConst := false } lit
    | none => .intLit nv .none true
  | _ => .intLit nv .none true

/-- Construct a typed literal/cast expression for compile-time constant `v` of type `qt`. -/
public def mkTypedConstExpr (env : ConstEvalEnv) (qt : QualType) (v : Int) : CppExpr :=
  mkTypedConstExprCore (resolveConstAlias env) (lookupConstEnumBase? env) qt v

/-- Convert `(qt, v)` to `ConstInt` given alias & enum hooks. -/
public partial def constIntOfQualTypeCore (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType) (qt : QualType) (v : Int)
    (lookupEnumBaseG? : Option (List String → Bool → Option QualType) := none)
    (realFnPtr : Bool := true) : ConstInt :=
  let rqt := resolveAlias qt
  let getEB (p : List String) (g : Bool) : Option QualType :=
    match lookupEnumBaseG? with
    | some f => f p g
    | none => lookupEnumBase p
  match rqt.ty with
  | .bool => constIntOfBool (v != 0)
  | .int s w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then constIntOfSignedBits s w v
    else constIntOfLit v .none true
  | .ptr _ | .nullptrTy => constIntOfSignedBits false 64 v
  | .fnPtr _ _ => constIntOfSignedBits false (if realFnPtr then 64 else 32) v
  | .enumTag path isG | .named path isG =>
    match getEB path isG with
    | some bty => constIntOfQualTypeCore resolveAlias lookupEnumBase bty v lookupEnumBaseG?
        realFnPtr
    | none => constIntOfLit v .none true
  | _ => constIntOfLit v .none true

/-- Convert a resolved `QualType` to `C0Type` for SysV LP64 layout queries. -/
public partial def constQualTypeToC0TypeCore (layoutEnv : LayoutEnv)
    (resolveAlias : QualType → QualType) (lookupEnumBase : List String → Option QualType)
    (qt : QualType)
    (resolveAggRef? : List String → Option C0Type := fun _ => none)
    (refAsPtr : Bool := false)
    (lookupEnumBaseG? : Option (List String → Bool → Option QualType) := none)
    (resolveAggRefG? : Option (List String → Bool → Option C0Type) := none)
    (realFnPtr : Bool := true) :
    Except String C0Type := do
  let getEB (p : List String) (g : Bool) : Option QualType :=
    match lookupEnumBaseG? with
    | some f => f p g
    | none => lookupEnumBase p
  let getAgg (p : List String) (g : Bool) : Option C0Type :=
    match resolveAggRefG? with
    | some f => f p g
    | none => resolveAggRef? p
  let rec go (t : QualType) : Except String C0Type := do
    let rqt := resolveAlias t
    match rqt.ty with
    | .void => pure .void
    | .bool => pure .bool
    | .int false 8 => pure .u8
    | .int false 16 => pure .u16
    | .int false 32 => pure .u32
    | .int false 64 => pure .u64
    | .int true 8 => pure .i8
    | .int true 16 => pure .i16
    | .int true 32 => pure .i32
    | .int true 64 => pure .i64
    | .f64 => pure .f64
    | .nullptrTy => pure (.ptr .void)
    | .ptr e => pure (.ptr (← go e))
    | .ref e | .rvalRef e =>
      let inner ← go e
      pure (if refAsPtr then .ptr inner else inner)
    | .array e len? => pure (.array (← go e) len?)
    | .structTag p isG | .named p isG =>
      if let some hit := getAgg p isG then
        pure hit
      else
        let k := manglePath p
        if layoutEnv.structs.contains k then pure (.structRef k)
        else if layoutEnv.unions.contains k then pure (.unionRef k)
        else if let some bty := getEB p isG then
          go bty
        else pure (.structRef k)
    | .unionTag p isG =>
      if let some hit := getAgg p isG then
        pure hit
      else
        let k := manglePath p
        if layoutEnv.unions.contains k then pure (.unionRef k)
        else if layoutEnv.structs.contains k then pure (.structRef k)
        else pure (.unionRef k)
    | .enumTag p isG =>
      match getEB p isG with
      | some bty => go bty
      | none => pure .i32
    | .anonAggregate isU flds =>
      let c0Flds ← flds.mapM fun f => do
        pure { name := f.name, ty := ← go f.ty, bitWidth := f.bitWidth }
      pure (.anonAggregate isU c0Flds)
    | .tuple ts => pure (.tuple (← ts.mapM go))
    | .optional e =>
      let et ← go e
      pure (.anonAggregate false [{ name := some "has_val", ty := .u8 },
        { name := some "val", ty := et }])
    | .expected ok err =>
      let ot ← go ok
      let et ← go err
      if ot == .void then
        pure (.anonAggregate false [{ name := some "ok", ty := .u8 },
          { name := some "err", ty := et }])
      else
        pure (.anonAggregate false [{ name := some "ok", ty := .u8 },
          { name := some "val", ty := ot }, { name := some "err", ty := et }])
    | .span e =>
      let et ← go e
      pure (.anonAggregate false [{ name := some "data", ty := .ptr et },
        { name := some "len", ty := .u64 }])
    | .uniquePtr e =>
      let et ← go e
      pure (.anonAggregate false [{ name := some "m_ptr", ty := .ptr et },
        { name := some "m_heap", ty := .ptr .void }])
    | .boringArray e =>
      let et ← go e
      pure (.anonAggregate false [{ name := some "m_data", ty := .ptr et },
        { name := some "m_size", ty := .u64 },
        { name := some "m_heap", ty := .ptr .void }])
    | .inplaceVector e cap =>
      let et ← go e
      let n := if cap == 0 then 1 else cap
      pure (.anonAggregate false [{ name := some "m_data", ty := .array et (some n) },
        { name := some "m_size", ty := .u64 }])
    | .fnPtr ret ps =>
      if realFnPtr then pure (.fnPtr (← go ret) (← ps.mapM go)) else pure .u32
    | other => throw s!"cannot compute layout for unresolved type {repr other}"
  go qt

/-- Convert a resolved `QualType` to `C0Type` for SysV LP64 layout queries under `env`. -/
def constQualTypeToC0Type (env : ConstEvalEnv) (qt : QualType) : Except String C0Type :=
  constQualTypeToC0TypeCore env.layoutEnv (resolveConstAlias env) (lookupConstEnumBase? env) qt
    (realFnPtr := env.realFnPtr)

/-- Compute SysV LP64 `(size, align)` of `qt` under `scope`. -/
def evalTypeSizeAlignCore (scope : ConstEvalScope) (qt : QualType)
    (fnNs? : Option (List String) := none) : Except String (Nat × Nat) := do
  let c0ty ← constQualTypeToC0TypeCore scope.layoutEnv (scope.resolveAliasAt fnNs?)
    (fun p => scope.lookupEnumBaseAt fnNs? p false) qt
    (fun p => scope.resolveAggRefAt fnNs? p false) scope.refAsPtr
    (some (scope.lookupEnumBaseAt fnNs?)) (some (scope.resolveAggRefAt fnNs?)) scope.realFnPtr
  typeSizeAlign scope.layoutEnv c0ty

/-- Compute byte offset of field `fld` inside aggregate type `qt` under `scope`,
falling back through `__base.` inheritance prefixes up to depth 16. -/
def evalFieldOffsetCore (scope : ConstEvalScope) (qt : QualType) (fld : String)
    (fnNs? : Option (List String) := none) : Except String Nat := do
  let c0ty ← constQualTypeToC0TypeCore scope.layoutEnv (scope.resolveAliasAt fnNs?)
    (fun p => scope.lookupEnumBaseAt fnNs? p false) qt
    (fun p => scope.resolveAggRefAt fnNs? p false) scope.refAsPtr
    (some (scope.lookupEnumBaseAt fnNs?)) (some (scope.resolveAggRefAt fnNs?)) scope.realFnPtr
  if let .ok off := fieldByteOffset scope.layoutEnv c0ty fld then
    return off
  let mut pfx := "__base"
  for _ in [:16] do
    if let .ok off := fieldByteOffset scope.layoutEnv c0ty s!"{pfx}.{fld}" then
      return off
    pfx := s!"{pfx}.__base"
  fieldByteOffset scope.layoutEnv c0ty fld

/-- Compute SysV LP64 `(size, align)` of `qt` under `env`. -/
def evalTypeSizeAlign (env : ConstEvalEnv) (qt : QualType) : Except String (Nat × Nat) := do
  let c0ty ← constQualTypeToC0Type env qt
  typeSizeAlign env.layoutEnv c0ty

/-- Compute byte offset of field `fld` inside aggregate type `qt` under `env`. -/
def evalFieldOffset (env : ConstEvalEnv) (qt : QualType) (fld : String) : Except String Nat :=
  evalFieldOffsetCore
    { layoutEnv := env.layoutEnv
      resolveAlias := resolveConstAlias env
      lookupEnumBase := lookupConstEnumBase? env
      realFnPtr := env.realFnPtr } qt fld

/-- Compute and register SysV LP64 layout for concrete aggregate `canonName` with explicit
header fields (`__base` / `__vtag`) and scope-aware type/enum/aggregate resolution. -/
public def ConstEvalEnv.registerClassLayoutWith (env : ConstEvalEnv) (canonName : String)
    (isUnion : Bool) (hdrFields : List FieldDecl) (cppFields : List CppFieldDecl)
    (resolveAlias : QualType → QualType)
    (lookupEnumBase : List String → Option QualType)
    (resolveAggRef? : List String → Option C0Type)
    (lookupEnumBaseG? : Option (List String → Bool → Option QualType) := none)
    (resolveAggRefG? : Option (List String → Bool → Option C0Type) := none) :
    ConstEvalEnv := Id.run do
  let mut c0Fields : List FieldDecl := hdrFields
  for f in cppFields do
    match constQualTypeToC0TypeCore env.layoutEnv resolveAlias lookupEnumBase f.ty
        resolveAggRef? (refAsPtr := true) lookupEnumBaseG? resolveAggRefG? env.realFnPtr with
    | .ok cty => c0Fields := c0Fields ++ [{ name := f.name, ty := cty, bitWidth := f.bitWidth }]
    | .error _ => return env
  let lay : AggregateLayout ←
    if c0Fields.isEmpty then
      pure { isUnion, size := 1, align := 1, fields := [] }
    else
      match layoutAggregate env.layoutEnv isUnion c0Fields with
      | .ok l => pure l
      | .error _ => return env
  let le :=
    if isUnion then
      { env.layoutEnv with unions := env.layoutEnv.unions.insert canonName lay }
    else
      { env.layoutEnv with structs := env.layoutEnv.structs.insert canonName lay }
  return { env with layoutEnv := le }

/-- Compute and register SysV LP64 layout for concrete `ClassDecl` `cd` under `canonName`. -/
def ConstEvalEnv.registerClassLayout (env : ConstEvalEnv) (canonName : String)
    (cd : ClassDecl) : ConstEvalEnv :=
  if cd.isForwardDecl || cd.baseClass.isSome || !cd.bases.isEmpty then env
  else
    let isPoly :=
      cd.methods.any (fun m => m.isVirtual || m.isOverride || m.isFinal || m.isPureVirtual) ||
      (cd.dtor.map (fun d => d.isVirtual || d.isOverride || d.isFinal || d.isPureVirtual)
        |>.getD false)
    let hdr := if isPoly then [{ name := some "__vtag", ty := .u32 }] else []
    env.registerClassLayoutWith canonName cd.isUnion hdr cd.fields
      (resolveConstAlias env) (lookupConstEnumBase? env) (fun _ => none)

private def constIntOfEnvQualType (env : ConstEvalEnv) (qt : QualType) (v : Int) : ConstInt :=
  constIntOfQualTypeCore (resolveConstAlias env) (lookupConstEnumBase? env) qt v none env.realFnPtr

private def topDeclNamesOfStmts (ss : List CppStmt) : List String :=
  ss.filterMap fun
    | .decl _ nm _ | .autoDecl _ nm _ | .ctorDecl _ nm _ => some nm
    | _ => none

private def popScopedTypedLocals (outer after : Std.HashMap String ConstInt)
    (declared : List String) : Std.HashMap String ConstInt :=
  outer.toList.foldl (fun m (k, v) =>
    m.insert k (if declared.contains k then v else after.getD k v)) {}

public inductive EvalFlow : Type
  | next
  | brk
  | cont
  | ret (val : Int)
  deriving BEq

private def nsPrefixes (ns : List String) : List (List String) := Id.run do
  let mut res : List (List String) := []
  let mut cur := ns
  for _ in [:ns.length] do
    res := res ++ [cur]
    cur := cur.dropLast
  return res ++ [[]]

private def lookupConstKeyExact? (consts : Std.HashMap String Int) (path : List String) :
    Option Int :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  (consts.get? joined).orElse fun () =>
    (consts.get? mangled).orElse fun () =>
      match path with
      | [s] => consts.get? s
      | _ => none

private def lookupConstKey? (consts : Std.HashMap String Int) (path : List String) : Option Int :=
  lookupConstKeyExact? consts path

private def lookupConstTyKeyExact? (constTys : Std.HashMap String QualType) (path : List String) :
    Option QualType :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  (constTys.get? joined).orElse fun () =>
    (constTys.get? mangled).orElse fun () =>
      match path with
      | [s] => constTys.get? s
      | _ => none

private def lookupConstTyKey? (constTys : Std.HashMap String QualType) (path : List String) :
    Option QualType :=
  lookupConstTyKeyExact? constTys path

private def lookupEvalFnExact? (fns : Std.HashMap String ConstEvalFn) (path : List String) :
    Option ConstEvalFn :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  (fns.get? joined).orElse fun () => fns.get? mangled

private def lookupEvalFnsExact (fnOvs : Std.HashMap String (List ConstEvalFn))
    (fns : Std.HashMap String ConstEvalFn) (path : List String) : List ConstEvalFn :=
  let joined := String.intercalate "::" path
  let mangled := manglePath path
  match fnOvs.get? joined with
  | some xs => xs
  | none =>
    match fnOvs.get? mangled with
    | some xs => xs
    | none =>
      match lookupEvalFnExact? fns path with
      | some f => [f]
      | none => []

private def resolveConstAliasInNs (env : ConstEvalEnv) (fnNs? : Option (List String))
    (qt : QualType) : QualType :=
  let rqt := resolveConstAlias env qt
  match fnNs?, rqt.ty with
  | some ns, .named path false =>
    let hit? := (nsPrefixes ns).findSome? fun pfx =>
      let full := pfx ++ path
      let k := manglePath full
      let j := String.intercalate "::" full
      if let some sub := (env.typeAliases.get? j).orElse (fun () => env.typeAliases.get? k) then
        some (resolveConstAlias env { sub with isConst := rqt.isConst || sub.isConst })
      else if env.layoutEnv.structs.contains k then
        some { ty := .structTag [k] false, isConst := rqt.isConst }
      else if env.layoutEnv.unions.contains k then
        some { ty := .unionTag [k] false, isConst := rqt.isConst }
      else if (lookupConstEnumBase? env full).isSome then
        some { ty := .enumTag [k] false, isConst := rqt.isConst }
      else none
    hit?.getD rqt
  | _, _ => rqt

/-- Build a `ConstEvalScope` backed by `env`. -/
public def ConstEvalEnv.toScope (env : ConstEvalEnv) : ConstEvalScope :=
  {
    layoutEnv := env.layoutEnv
    realFnPtr := env.realFnPtr
    resolveAlias := resolveConstAlias env
    lookupEnumBase := lookupConstEnumBase? env
    resolveType := fun fnNs? qt => pure (resolveConstAliasInNs env fnNs? qt)
    lookupConst := fun fnNs? path isG isQual =>
      if isG then
        pure ((lookupConstKey? env.consts path).map fun v =>
          (lookupConstTyKey? env.constTys path, v))
      else
        match fnNs? with
        | some ns =>
          let nsHit := (nsPrefixes ns).findSome? fun pfx =>
            let fp := pfx ++ path
            (lookupConstKeyExact? env.consts fp).map fun v =>
              (lookupConstTyKeyExact? env.constTys fp, v)
          if let some hit := nsHit then pure (some hit)
          else if !isQual then
            match path with
            | [nm] => pure ((env.consts.get? nm).map fun v => (env.constTys.get? nm, v))
            | _ => pure none
          else
            pure ((lookupConstKey? env.consts path).map fun v =>
              (lookupConstTyKey? env.constTys path, v))
        | none =>
          if !isQual then
            match path with
            | [nm] => pure ((env.consts.get? nm).map fun v => (env.constTys.get? nm, v))
            | _ => pure none
          else
            pure ((lookupConstKey? env.consts path).map fun v =>
              (lookupConstTyKey? env.constTys path, v))
    lookupSizeofSym? := fun fnNs? path isG =>
      if isG then lookupConstTyKey? env.constTys path
      else
        let nsHit := match fnNs? with
          | some ns => (nsPrefixes ns).findSome? fun pfx =>
            lookupConstTyKeyExact? env.constTys (pfx ++ path)
          | none => none
        nsHit.orElse fun () =>
          if path.length == 1 then path.head?.bind env.constTys.get?
          else lookupConstTyKey? env.constTys path
    lookupFn := fun fnNs? path isG =>
      if isG then lookupEvalFnExact? env.fns path
      else
        let nsHit := match fnNs? with
          | some ns => (nsPrefixes ns).findSome? fun pfx =>
            lookupEvalFnExact? env.fns (pfx ++ path)
          | none => none
        nsHit.orElse fun () => lookupEvalFnExact? env.fns path
    lookupFns? := some fun fnNs? path isG =>
      if isG then lookupEvalFnsExact env.fnOverloads env.fns path
      else
        let nsHit := match fnNs? with
          | some ns => (nsPrefixes ns).findSome? fun pfx =>
            let xs := lookupEvalFnsExact env.fnOverloads env.fns (pfx ++ path)
            if xs.isEmpty then none else some xs
          | none => none
        nsHit.getD (lookupEvalFnsExact env.fnOverloads env.fns path)
    isScopedEnum := fun path =>
      let joined := String.intercalate "::" path
      let mangled := manglePath path
      env.scopedEnums.contains joined || env.scopedEnums.contains mangled ||
        (match path with | [s] => env.scopedEnums.contains s | _ => false)
  }

private def lookupFieldC0Ty (layoutEnv : LayoutEnv) (aggC0Ty : C0Type) (fld : String) :
    Except String C0Type := do
  let extractTy : FieldLoc → C0Type
    | .regular _ ty _ => ty
    | .bitfield _ _ _ _ dty => dty
  if let .ok loc := lookupField layoutEnv aggC0Ty fld then
    return extractTy loc
  let mut pfx := "__base"
  for _ in [:16] do
    if let .ok loc := lookupField layoutEnv aggC0Ty s!"{pfx}.{fld}" then
      return extractTy loc
    pfx := s!"{pfx}.__base"
  let loc ← lookupField layoutEnv aggC0Ty fld
  pure (extractTy loc)

private partial def inferSizeofQualOrC0 (scope : ConstEvalScope)
    (fnNs? : Option (List String)) (locals : Std.HashMap String ConstInt)
    (e : CppExpr) : Except String (Sum QualType C0Type) := do
  let toC0 (qt : QualType) : Except String C0Type := do
    let rqt := (scope.resolveType fnNs? qt).toOption.getD qt
    constQualTypeToC0TypeCore scope.layoutEnv (scope.resolveAliasAt fnNs?)
      (fun p => scope.lookupEnumBaseAt fnNs? p false) rqt
      (fun p => scope.resolveAggRefAt fnNs? p false) scope.refAsPtr
      (some (scope.lookupEnumBaseAt fnNs?)) (some (scope.resolveAggRefAt fnNs?)) scope.realFnPtr
  let resolveQt (qt : QualType) : QualType :=
    scope.resolveAliasAt fnNs? ((scope.resolveType fnNs? qt).toOption.getD qt)
  match e with
  | .boolLit _ => pure (.inl (QualType.plain .bool))
  | .intLit v suf isDec =>
    match intLitType v suf isDec with
    | .int s w => pure (.inl (QualType.plain (.int s w)))
    | _ => pure (.inl (QualType.plain CppType.i32))
  | .floatLit _ => pure (.inl (QualType.plain .f64))
  | .nullptr => pure (.inl (QualType.plain .nullptrTy))
  | .cast t _ | .staticCast t _ | .reinterpretCast t _ =>
    pure (.inl (resolveQt t))
  | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ | .sizeofPack _ =>
    pure (.inl (QualType.plain CppType.u64))
  | .var nm =>
    if fnNs?.isNone then
      if let some lty := scope.localTys.get? nm then
        return .inl (resolveQt lty)
    match locals.get? nm with
    | some c => pure (.inl (qualTypeOfConstInt c))
    | none =>
      if fnNs?.isNone && scope.shadowedConsts.contains nm then
        throw s!"unsupported 'sizeof(expr)' in compile-time constant: {repr e}"
      match scope.lookupSizeofSym? fnNs? [nm] false with
      | some qt => pure (.inl (resolveQt qt))
      | none => throw s!"unsupported 'sizeof(expr)' in compile-time constant: {repr e}"
  | .qualVar p isG =>
    match scope.lookupSizeofSym? fnNs? p isG with
    | some qt => pure (.inl (resolveQt qt))
    | none => throw s!"unsupported 'sizeof(expr)' in compile-time constant: {repr e}"
  | .unary .addrOf _ => pure (.inr (.ptr .void))
  | .unary .lognot _ => pure (.inl (QualType.plain .bool))
  | .unary .deref ptrE =>
    match ← inferSizeofQualOrC0 scope fnNs? locals ptrE with
    | .inl qt =>
      let rqt := resolveQt qt.stripRef
      match rqt.ty with
      | .ptr inner | .array inner _ | .uniquePtr inner => pure (.inl (resolveQt inner))
      | _ => throw s!"unsupported 'sizeof(*expr)' in compile-time constant: {repr e}"
    | .inr c0 =>
      match c0 with
      | .ptr inner | .array inner _ => pure (.inr inner)
      | _ => throw s!"unsupported 'sizeof(*expr)' in compile-time constant: {repr e}"
  | .index arrE _ =>
    match ← inferSizeofQualOrC0 scope fnNs? locals arrE with
    | .inl qt =>
      let rqt := resolveQt qt.stripRef
      match rqt.ty with
      | .ptr inner | .array inner _ | .span inner
      | .boringArray inner | .inplaceVector inner _ => pure (.inl (resolveQt inner))
      | _ => throw s!"unsupported 'sizeof(arr[i])' in compile-time constant: {repr e}"
    | .inr c0 =>
      match c0 with
      | .ptr inner | .array inner _ => pure (.inr inner)
      | _ => throw s!"unsupported 'sizeof(arr[i])' in compile-time constant: {repr e}"
  | .field objE fld =>
    let aggC0 ← match ← inferSizeofQualOrC0 scope fnNs? locals objE with
      | .inl qt => toC0 qt.stripRef
      | .inr c0 => pure c0
    pure (.inr (← lookupFieldC0Ty scope.layoutEnv aggC0 fld))
  | .arrow ptrE fld =>
    let aggC0 ← match ← inferSizeofQualOrC0 scope fnNs? locals ptrE with
      | .inl qt =>
        let rqt := resolveQt qt.stripRef
        match rqt.ty with
        | .ptr inner | .uniquePtr inner => toC0 inner
        | _ => throw s!"unsupported 'sizeof(ptr->fld)' in compile-time constant: {repr e}"
      | .inr c0 =>
        match c0 with
        | .ptr inner => pure inner
        | _ => throw s!"unsupported 'sizeof(ptr->fld)' in compile-time constant: {repr e}"
    pure (.inr (← lookupFieldC0Ty scope.layoutEnv aggC0 fld))
  | _ => throw s!"unsupported 'sizeof(expr)' in compile-time constant: {repr e}"

private partial def scalarShapeOfQualType (scope : ConstEvalScope) (fnNs? : Option (List String))
    (qt : QualType) (fuel : Nat := 16) : Option (Bool × Bool × Nat) :=
  if fuel == 0 then none
  else
    let r1 := (scope.resolveType fnNs? qt).toOption.getD qt
    let rqt := scope.resolveAliasAt fnNs? r1.stripRef
    match rqt.ty with
    | .bool => some (true, false, 1)
    | .int s w => if w == 8 || w == 16 || w == 32 || w == 64 then some (false, s, w) else none
    | .enumTag p isG | .named p isG =>
      (scope.lookupEnumBaseAt fnNs? p isG).bind fun bty =>
        scalarShapeOfQualType scope fnNs? bty (fuel - 1)
    | _ => none

private partial def constIntCastQual (scope : ConstEvalScope) (fnNs? : Option (List String))
    (qt : QualType) (v : Int) (fuel : Nat := 16) : Except String ConstInt := do
  if fuel == 0 then
    throw "cyclic alias in constant cast"
  let rqt := scope.resolveAliasAt fnNs? qt
  match rqt.ty with
  | .bool => pure (constIntOfBool (v != 0))
  | .int s w =>
    if w == 8 || w == 16 || w == 32 || w == 64 then pure (constIntOfSignedBits s w v)
    else throw s!"unsupported integer width {w} in constant cast"
  | .ptr _ =>
    if v == 0 then pure (constIntOfSignedBits false 64 0)
    else throw "cannot cast non-zero integer to pointer in constant expression"
  | .fnPtr _ _ =>
    if v == 0 then pure (constIntOfSignedBits false (if scope.realFnPtr then 64 else 32) 0)
    else throw "cannot cast non-zero integer to function pointer in constant expression"
  | .enumTag path isG | .named path isG =>
    match scope.lookupEnumBaseAt fnNs? path isG with
    | some bty => constIntCastQual scope fnNs? bty v (fuel - 1)
    | none =>
      throw (s!"unresolved or non-integral cast target '{String.intercalate "::" path}' " ++
        "in constant expression")
  | other =>
    throw s!"unsupported non-integral cast target {repr other} in constant expression"

private def isBetterConstRank (a b : List Nat) : Bool :=
  a.length == b.length &&
  (a.zip b).all (fun (x, y) => x ≤ y) &&
  (a.zip b).any (fun (x, y) => x < y)

private def selectConstexprOverload (scope : ConstEvalScope) (cands : List ConstEvalFn)
    (argShapes : List (Bool × Bool × Nat)) (callLabel : String) :
    Except String ConstEvalFn := do
  let viableArity := cands.filter fun ent =>
    argShapes.length ≤ ent.params.length &&
      (ent.params.drop argShapes.length).all (·.defaultVal.isSome)
  if viableArity.isEmpty then
    match cands with
    | [ent] =>
      if argShapes.length > ent.params.length then
        throw s!"too many arguments to constexpr function '{ent.name}'"
      else
        throw s!"too few arguments to constexpr function '{ent.name}'"
    | _ => throw s!"no matching constexpr overload for '{callLabel}'"
  if let [one] := viableArity then
    return one
  let mut ranked : List (ConstEvalFn × List Nat) := []
  for ent in viableArity do
    let calleeNs? := some ent.curNs
    let mut rs : List Nat := []
    let mut ok := true
    for i in [:argShapes.length] do
      let (ab, asg, aw) := argShapes[i]!
      let p := ent.params[i]!
      match scalarShapeOfQualType scope calleeNs? p.ty with
      | some (pb, psg, pw) =>
        let r : Nat :=
          if ab == pb && asg == psg && aw == pw then 0
          else if !ab && !pb && asg == psg && pw ≥ aw then 1
          else 2
        rs := rs ++ [r]
      | none => ok := false
    if ok then ranked := ranked ++ [(ent, rs)]
  let winners := ranked.filter fun (_, rA) =>
    !ranked.any fun (_, rB) => isBetterConstRank rB rA
  match winners with
  | [(w, _)] => pure w
  | _ => throw s!"ambiguous call to overloaded constexpr function '{callLabel}'"

/-- Statically infer `(isBool, signed, bits)` of a constant expression without evaluating it
(used for ternary common-type computation when the untaken branch is unevaluated). -/
private partial def inferConstIntTypeWithScope (scope : ConstEvalScope)
    (initNs : List String) (fnNs? : Option (List String))
    (locals : Std.HashMap String ConstInt) (fuel : Nat) (e : CppExpr) :
    Option (Bool × Bool × Nat) :=
  if fuel == 0 then none
  else
    let promoteShape (s : Bool × Bool × Nat) : Bool × Nat :=
      if s.1 || s.2.2 < 32 then (true, 32) else (s.2.1, s.2.2)
    match e with
    | .intLit v suf isDec =>
      let c := constIntOfLit v suf isDec
      some (false, c.signed, c.bits)
    | .boolLit _ => some (true, false, 1)
    | .var nm =>
      if let some v := scope.extraIntLocals.get? nm then
        let c := constIntOfLit v .none true
        some (false, c.signed, c.bits)
      else if let some c := locals.get? nm then
        some (c.isBool, c.signed, c.bits)
      else if fnNs?.isNone && scope.localTys.contains nm then
        (scope.localTys.get? nm).bind (scalarShapeOfQualType scope fnNs?)
      else if fnNs?.isNone && scope.shadowedConsts.contains nm then
        none
      else
        match scope.lookupConst fnNs? [nm] false false with
        | .ok (some (some cty, _)) => scalarShapeOfQualType scope fnNs? cty
        | .ok (some (none, v)) =>
          let c := constIntOfLit v .none true
          some (false, c.signed, c.bits)
        | _ =>
          (scope.lookupSizeofSym? fnNs? [nm] false).bind (scalarShapeOfQualType scope fnNs?)
    | .qualVar path isG =>
      let qualLoc? : Option ConstInt :=
        if scope.checkQualLocals then
          let qk := String.intercalate "::" path
          let hit1 := if !isG then locals.get? qk else none
          hit1.orElse fun () =>
            let curNs := fnNs?.getD initNs
            locals.get? (String.intercalate "::" (if isG then path else curNs ++ path))
        else none
      match qualLoc? with
      | some c => some (c.isBool, c.signed, c.bits)
      | none =>
        match scope.lookupConst fnNs? path isG true with
        | .ok (some (some cty, _)) => scalarShapeOfQualType scope fnNs? cty
        | .ok (some (none, v)) =>
          let c := constIntOfLit v .none true
          some (false, c.signed, c.bits)
        | _ =>
          (scope.lookupSizeofSym? fnNs? path isG).bind (scalarShapeOfQualType scope fnNs?)
    | .cast ty _ | .staticCast ty _ => scalarShapeOfQualType scope fnNs? ty
    | .sizeofTy _ | .sizeofExpr _ | .alignofTy _ | .offsetof _ _ | .sizeofPack _ =>
      some (false, false, 64)
    | .unary .lognot _ => some (true, false, 1)
    | .unary .pos s | .unary .neg s | .unary .bitnot s =>
      (inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) s).map fun sh =>
        let (ps, pw) := promoteShape sh
        (false, ps, pw)
    | .binary op l r =>
      match op with
      | .eq | .ne | .lt | .le | .gt | .ge | .logand | .logor => some (true, false, 1)
      | .shl | .shr =>
        (inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) l).map fun sh =>
          let (ps, pw) := promoteShape sh
          (false, ps, pw)
      | _ =>
        match inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) l,
              inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) r with
        | some s1, some s2 =>
          let (p1s, p1w) := promoteShape s1
          let (p2s, p2w) := promoteShape s2
          let (cs, cw) := usualArithSignedBits p1s p1w p2s p2w
          some (false, cs, cw)
        | _, _ => none
    | .ternary _ t f =>
      match inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) t,
            inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) f with
      | some s1, some s2 =>
        if s1.1 && s2.1 then some (true, false, 1)
        else
          let (p1s, p1w) := promoteShape s1
          let (p2s, p2w) := promoteShape s2
          let (cs, cw) := usualArithSignedBits p1s p1w p2s p2w
          some (false, cs, cw)
      | _, _ => none
    | .call path isG args =>
      let cands := scope.lookupFnCandidates fnNs? path isG
      match cands with
      | [] => none
      | [ent] => scalarShapeOfQualType scope (some ent.curNs) ent.retTy
      | _ =>
        match args.mapM (inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1)) with
        | some argShs =>
          match selectConstexprOverload scope cands argShs (String.intercalate "::" path) with
          | .ok ent => scalarShapeOfQualType scope (some ent.curNs) ent.retTy
          | .error _ => none
        | none => none
    | _ => none

mutual
  /-- Evaluate a compile-time constant expression with exact C++ width & signedness under
  an explicit `ConstEvalScope` (`initNs` is the top-level namespace, `fnNs?` overrides scope
  inside active `constexpr` function calls). -/
  public partial def evalConstTypedWithScope (scope : ConstEvalScope)
      (initNs : List String := []) (fnNs? : Option (List String) := none)
      (locals : Std.HashMap String ConstInt := {})
      (fuel : Nat := 2048) (e : CppExpr) : Except String ConstInt := do
    if fuel == 0 then
      throw "constexpr evaluation exceeded step budget"
    let toCiAt (ns? : Option (List String)) (qt : QualType) (v : Int) : ConstInt :=
      constIntOfQualTypeCore (scope.resolveAliasAt ns?)
        (fun p => scope.lookupEnumBaseAt ns? p false) qt v
        (some (scope.lookupEnumBaseAt ns?)) scope.realFnPtr
    let toCi := toCiAt fnNs?
    match e with
    | .intLit v suf isDec => pure (constIntOfLit v suf isDec)
    | .boolLit b => pure (constIntOfBool b)
    | .var nm =>
      if let some v := scope.extraIntLocals.get? nm then
        pure (constIntOfLit v .none true)
      else if let some c := locals.get? nm then pure c
      else if fnNs?.isNone && scope.shadowedConsts.contains nm then
        throw s!"'{nm}' is not a compile-time constant"
      else
        match ← scope.lookupConst fnNs? [nm] false false with
        | some (some cty, v) => pure (toCi cty v)
        | some (none, v) => pure (constIntOfLit v .none true)
        | none => throw s!"'{nm}' is not a compile-time constant"
    | .qualVar path isG =>
      if scope.checkQualLocals then
        let qk := String.intercalate "::" path
        if !isG then
          if let some c := locals.get? qk then return c
        let curNs := fnNs?.getD initNs
        let fullQk := String.intercalate "::" (if isG then path else curNs ++ path)
        if let some c := locals.get? fullQk then return c
      match ← scope.lookupConst fnNs? path isG true with
      | some (some cty, v) => pure (toCi cty v)
      | some (none, v) => pure (constIntOfLit v .none true)
      | none => throw s!"'{String.intercalate "::" path}' is not a compile-time constant"
    | .reinterpretCast _ _ =>
      throw "'reinterpret_cast' is not allowed in a constant expression"
    | .cast ty s | .staticCast ty s =>
      let c ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) s
      let rty ← scope.resolveType fnNs? ty
      constIntCastQual scope fnNs? rty c.val
    | .sizeofTy ty =>
      let rty ← scope.resolveType fnNs? ty
      let (sz, _) ← evalTypeSizeAlignCore scope rty fnNs?
      pure (constIntOfSignedBits false 64 (Int.ofNat sz))
    | .alignofTy ty =>
      let rty ← scope.resolveType fnNs? ty
      let (_, al) ← evalTypeSizeAlignCore scope rty fnNs?
      pure (constIntOfSignedBits false 64 (Int.ofNat al))
    | .offsetof ty fld =>
      let rty ← scope.resolveType fnNs? ty
      let off ← evalFieldOffsetCore scope rty fld fnNs?
      pure (constIntOfSignedBits false 64 (Int.ofNat off))
    | .sizeofExpr sub =>
      let (sz, _) ← match ← inferSizeofQualOrC0 scope fnNs? locals sub with
        | .inl qt => evalTypeSizeAlignCore scope qt fnNs?
        | .inr c0ty => typeSizeAlign scope.layoutEnv c0ty
      pure (constIntOfSignedBits false 64 (Int.ofNat sz))
    | .unary op s =>
      evalConstIntUnary op (← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) s)
    | .binary .logand l r =>
      let vl ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) l
      if vl.val == 0 then pure (constIntOfBool false)
      else
        let vr ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) r
        pure (constIntOfBool (vr.val != 0))
    | .binary .logor l r =>
      let vl ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) l
      if vl.val != 0 then pure (constIntOfBool true)
      else
        let vr ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) r
        pure (constIntOfBool (vr.val != 0))
    | .binary op l r =>
      let cl ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) l
      let cr ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) r
      evalConstIntBinary op cl cr
    | .ternary c t f =>
      let vc ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) c
      let (chosen, other) := if vc.val != 0 then (t, f) else (f, t)
      let res ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) chosen
      let otherSh? := inferConstIntTypeWithScope scope initNs fnNs? locals (fuel - 1) other
      match otherSh? with
      | some (oIsBool, os, ow) =>
        if res.isBool && oIsBool then pure res
        else
          let pr := res.promote
          let (poS, poW) := if oIsBool || ow < 32 then (true, 32) else (os, ow)
          let (cs, cw) := usualArithSignedBits pr.signed pr.bits poS poW
          pure (constIntOfSignedBits cs cw pr.val)
      | none =>
        throw "cannot determine common type of ternary branches in constant expression"
    | .call path isG args =>
      if !scope.allowFnCalls then
        throw s!"expression is not a compile-time constant: {repr e}"
      let cands := scope.lookupFnCandidates fnNs? path isG
      if cands.isEmpty then
        throw s!"call to non-constexpr function '{String.intercalate "::" path}'"
      let argVals ← args.mapM (evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1))
      let argShapes := argVals.map fun c => (c.isBool, c.signed, c.bits)
      let ent ← selectConstexprOverload scope cands argShapes (String.intercalate "::" path)
      let calleeNs? := some ent.curNs
      let mut callLocs : Std.HashMap String ConstInt := {}
      for i in [:ent.params.length] do
        let p := ent.params[i]!
        let rawC ← match argVals[i]? with
          | some av => pure av
          | none =>
            match p.defaultVal with
            | some defE =>
              evalConstTypedWithScope scope initNs calleeNs? {} (fuel - 1) defE
            | none => throw s!"too few arguments to constexpr function '{ent.name}'"
        let rty := (scope.resolveType calleeNs? p.ty).toOption.getD p.ty
        if let some pnm := p.name then
          callLocs := callLocs.insert pnm (toCiAt calleeNs? rty rawC.val)
      let (fl, _) ← evalConstStmtListWithScope scope initNs calleeNs? callLocs (fuel - 1) ent.body
      match fl with
      | .ret rv =>
        let rRet := (scope.resolveType calleeNs? ent.retTy).toOption.getD ent.retTy
        pure (toCiAt calleeNs? rRet rv)
      | _ => throw s!"constexpr function '{ent.name}' did not return a value"
    | other =>
      throw s!"expression is not a compile-time constant: {repr other}"

  private partial def evalConstStmtListWithScope (scope : ConstEvalScope)
      (initNs : List String) (fnNs? : Option (List String))
      (locals : Std.HashMap String ConstInt) (fuel : Nat) (stmts : List CppStmt) :
      Except String (EvalFlow × Std.HashMap String ConstInt) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step budget"
    let mut cur := locals
    for s in stmts do
      let (fl, next) ← evalConstStmtWithScope scope initNs fnNs? cur (fuel - 1) s
      cur := next
      if fl != .next then return (fl, cur)
    pure (.next, cur)

  private partial def evalConstStmtWithScope (scope : ConstEvalScope)
      (initNs : List String) (fnNs? : Option (List String))
      (locals : Std.HashMap String ConstInt) (fuel : Nat) (s : CppStmt) :
      Except String (EvalFlow × Std.HashMap String ConstInt) := do
    if fuel == 0 then throw "constexpr evaluation exceeded step budget"
    let toCi (qt : QualType) (v : Int) : ConstInt :=
      constIntOfQualTypeCore (scope.resolveAliasAt fnNs?)
        (fun p => scope.lookupEnumBaseAt fnNs? p false) qt v
        (some (scope.lookupEnumBaseAt fnNs?)) scope.realFnPtr
    let recastLocal (nm : String) (v : Int) : ConstInt :=
      match locals.get? nm with
      | some old =>
        if old.isBool then constIntOfBool (v != 0)
        else constIntOfSignedBits old.signed old.bits v
      | none => constIntOfLit v .none true
    match s with
    | .empty | .usingStmt _ => pure (.next, locals)
    | .staticAssertStmt c msg =>
      let vc ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) c
      if vc.val == 0 then throw s!"static assertion failed: \"{msg}\""
      pure (.next, locals)
    | .block ss =>
      let (fl, after) ← evalConstStmtListWithScope scope initNs fnNs? locals (fuel - 1) ss
      pure (fl, popScopedTypedLocals locals after (topDeclNamesOfStmts ss))
    | .decl ty nm (.expr e) =>
      let c ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) e
      let rty := (scope.resolveType fnNs? ty).toOption.getD ty
      pure (.next, locals.insert nm (toCi rty c.val))
    | .decl ty nm .zeroInit =>
      let rty := (scope.resolveType fnNs? ty).toOption.getD ty
      pure (.next, locals.insert nm (toCi rty 0))
    | .autoDecl _ nm e =>
      let c ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) e
      pure (.next, locals.insert nm c)
    | .assign (.var nm) op? rhs =>
      let rc ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) rhs
      let nv ← match op? with
        | none =>
          if !locals.contains nm then
            throw s!"assignment to undeclared local '{nm}' in constexpr function"
          pure rc.val
        | some bop =>
          let some prev := locals.get? nm
            | throw s!"compound assignment to undeclared local '{nm}' in constexpr function"
          pure (← evalConstIntBinary bop prev rc).val
      pure (.next, locals.insert nm (recastLocal nm nv))
    | .incDec (.var nm) isInc =>
      let some prev := locals.get? nm
        | throw s!"increment/decrement of undeclared local '{nm}' in constexpr function"
      if prev.isBool then
        if isInc then pure (.next, locals.insert nm (constIntOfBool true))
        else throw "cannot decrement 'bool' in constexpr function"
      else
        let stepC ← evalConstIntBinary (if isInc then .add else .sub) prev
          (constIntOfSignedBits true 32 1)
        pure (.next, locals.insert nm (recastLocal nm stepC.val))
    | .ifStmt c t e? | .ifConstexprStmt c t e? =>
      let vc ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) c
      if vc.val != 0 then
        let (fl, after) ← evalConstStmtWithScope scope initNs fnNs? locals (fuel - 1) t
        pure (fl, popScopedTypedLocals locals after (topDeclNamesOfStmts [t]))
      else match e? with
        | some els =>
          let (fl, after) ← evalConstStmtWithScope scope initNs fnNs? locals (fuel - 1) els
          pure (fl, popScopedTypedLocals locals after (topDeclNamesOfStmts [els]))
        | none => pure (.next, locals)
    | .whileStmt c b =>
      let mut cur := locals
      let mut bud := fuel
      let bodyDecls := topDeclNamesOfStmts [b]
      while bud > 0 do
        bud := bud - 1
        let vc ← evalConstTypedWithScope scope initNs fnNs? cur bud c
        if vc.val == 0 then return (.next, cur)
        let (fl, next0) ← evalConstStmtWithScope scope initNs fnNs? cur bud b
        let next := popScopedTypedLocals cur next0 bodyDecls
        cur := next
        match fl with
        | .next | .cont => pure ()
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
      throw "constexpr while loop exceeded step budget"
    | .doWhileStmt b c =>
      let mut cur := locals
      let mut bud := fuel
      let bodyDecls := topDeclNamesOfStmts [b]
      while bud > 0 do
        bud := bud - 1
        let (fl, next0) ← evalConstStmtWithScope scope initNs fnNs? cur bud b
        let next := popScopedTypedLocals cur next0 bodyDecls
        cur := next
        match fl with
        | .brk => return (.next, cur)
        | .ret rv => return (.ret rv, cur)
        | .next | .cont =>
          let vc ← evalConstTypedWithScope scope initNs fnNs? cur bud c
          if vc.val == 0 then return (.next, cur)
      throw "constexpr do-while loop exceeded step budget"
    | .forStmt i? c? st? b =>
      let initDecls := match i? with
        | some (.block ss) => topDeclNamesOfStmts ss
        | some initS => topDeclNamesOfStmts [initS]
        | none => []
      let bodyDecls := topDeclNamesOfStmts [b]
      let (_, cur0) ← match i? with
        | some initS => evalConstStmtWithScope scope initNs fnNs? locals (fuel - 1) initS
        | none => pure (.next, locals)
      let mut cur := cur0
      let mut bud := fuel
      while bud > 0 do
        bud := bud - 1
        if let some ce := c? then
          let vc ← evalConstTypedWithScope scope initNs fnNs? cur bud ce
          if vc.val == 0 then return (.next, popScopedTypedLocals locals cur initDecls)
        let (fl, next1Raw) ← evalConstStmtWithScope scope initNs fnNs? cur bud b
        let next1 := popScopedTypedLocals cur next1Raw bodyDecls
        match fl with
        | .brk => return (.next, popScopedTypedLocals locals next1 initDecls)
        | .ret rv => return (.ret rv, popScopedTypedLocals locals next1 initDecls)
        | .next | .cont =>
          let (_, next2) ← match st? with
            | some stS => evalConstStmtWithScope scope initNs fnNs? next1 bud stS
            | none => pure (.next, next1)
          cur := next2
      throw "constexpr for loop exceeded step budget"
    | .switchStmt scrut arms =>
      let sc ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) scrut
      let sv := sc.val
      let mut hitIdx? : Option Nat := none
      let mut defIdx? : Option Nat := none
      for k in [:arms.length] do
        let arm := arms[k]!
        if arm.hasDefault && defIdx?.isNone then defIdx? := some k
        for ve in arm.vals do
          let av ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) ve
          let avNorm := if sc.isBool then (if av.val != 0 then 1 else 0)
            else normConstSignedBits sc.signed sc.bits av.val
          if avNorm == sv && hitIdx?.isNone then hitIdx? := some k
      let some startIdx := hitIdx?.orElse (fun () => defIdx?) | return (.next, locals)
      let mut cur := locals
      let mut switchDecls : List String := []
      for k in [startIdx:arms.length] do
        switchDecls := switchDecls ++ topDeclNamesOfStmts arms[k]!.body
        let (fl, next) ←
          evalConstStmtListWithScope scope initNs fnNs? cur (fuel - 1) arms[k]!.body
        cur := next
        match fl with
        | .brk => return (.next, popScopedTypedLocals locals cur switchDecls)
        | .ret rv => return (.ret rv, popScopedTypedLocals locals cur switchDecls)
        | .cont => return (.cont, popScopedTypedLocals locals cur switchDecls)
        | .next => pure ()
      pure (.next, popScopedTypedLocals locals cur switchDecls)
    | .breakStmt => pure (.brk, locals)
    | .continueStmt => pure (.cont, locals)
    | .retStmt [e] =>
      let c ← evalConstTypedWithScope scope initNs fnNs? locals (fuel - 1) e
      pure (.ret c.val, locals)
    | other =>
      throw s!"unsupported statement in constexpr function evaluation: {repr other}"
end

/-- Evaluate a compile-time integer/boolean constant expression under `scope`. -/
public def evalConstIntWithScope (scope : ConstEvalScope) (initNs : List String := [])
    (locals : Std.HashMap String Int := {}) (fuel : Nat := 2048) (e : CppExpr) :
    Except String Int := do
  let typedLocs := locals.toList.foldl (fun m (k, v) =>
    m.insert k (constIntOfLit v .none true)) ({} : Std.HashMap String ConstInt)
  pure (← evalConstTypedWithScope scope initNs none typedLocs fuel e).val

/-- Evaluate a constant expression under explicit `scope` with typed `(QualType × Int)` locals. -/
public def evalConstTypedWithScopeTypedLocals (scope : ConstEvalScope) (initNs : List String := [])
    (typedLocals : Std.HashMap String (QualType × Int) := {})
    (fuel : Nat := 2048) (e : CppExpr) : Except String ConstInt := do
  let locs := typedLocals.toList.foldl (fun m (k, (qt, v)) =>
    m.insert k (constIntOfQualTypeCore scope.resolveAlias scope.lookupEnumBase qt v
      (some (scope.lookupEnumBaseAt none)) scope.realFnPtr))
    ({} : Std.HashMap String ConstInt)
  evalConstTypedWithScope scope initNs none locs fuel e

/-- Infer `(canonicalEnumKey, isScoped)` for a compile-time constant expression `e` if it has
enumeration type (returns `none` for integral/boolean expressions). -/
public partial def inferConstExprEnumTag? (scope : ConstEvalScope) (initNs : List String := [])
    (fnNs? : Option (List String) := none)
    (typedLocals : Std.HashMap String (QualType × Int) := {})
    (fuel : Nat := 64) (e : CppExpr) : Option (String × Bool) :=
  if fuel == 0 then none
  else
    let fromTy (qt : QualType) : Option (String × Bool) :=
      enumIdentityOfQualType scope fnNs? qt
    match e with
    | .var nm =>
      if let some (qt, _) := typedLocals.get? nm then fromTy qt
      else if fnNs?.isNone && scope.shadowedConsts.contains nm then none
      else match scope.lookupConst fnNs? [nm] false false with
        | .ok (some (some cty, _)) => fromTy cty
        | _ => none
    | .qualVar path isG =>
      match scope.lookupConst fnNs? path isG true with
        | .ok (some (some cty, _)) => fromTy cty
        | _ => none
    | .cast ty _ | .staticCast ty _ => fromTy ty
    | .call path isG args =>
      let cands := scope.lookupFnCandidates fnNs? path isG
      match cands with
      | [ent] => enumIdentityOfQualType scope (some ent.curNs) ent.retTy
      | _ =>
        let argVals? := args.mapM fun a =>
          (evalConstTypedWithScopeTypedLocals scope initNs typedLocals (fuel * 16) a).toOption
        match argVals? with
        | some avs =>
          let shs := avs.map fun c => (c.isBool, c.signed, c.bits)
          match selectConstexprOverload scope cands shs (String.intercalate "::" path) with
          | .ok ent => enumIdentityOfQualType scope (some ent.curNs) ent.retTy
          | .error _ => none
        | none => none
    | .ternary c t f =>
      match evalConstTypedWithScopeTypedLocals scope initNs typedLocals (fuel * 16) c with
      | .ok vc =>
        inferConstExprEnumTag? scope initNs fnNs? typedLocals (fuel - 1)
          (if vc.val != 0 then t else f)
      | .error _ =>
        inferConstExprEnumTag? scope initNs fnNs? typedLocals (fuel - 1) t
    | _ => none

/-- Evaluate an integer/boolean constant expression under explicit `scope` with typed locals. -/
public def evalConstIntWithScopeTypedLocals (scope : ConstEvalScope) (initNs : List String := [])
    (typedLocals : Std.HashMap String (QualType × Int) := {})
    (fuel : Nat := 2048) (e : CppExpr) : Except String Int := do
  pure (← evalConstTypedWithScopeTypedLocals scope initNs typedLocals fuel e).val

/-- Evaluate a constant expression under `env` with typed `(QualType × Int)` locals. -/
public def evalConstTypedWithTypedLocals (env : ConstEvalEnv)
    (typedLocals : Std.HashMap String (QualType × Int) := {})
    (fuel : Nat := 2048) (e : CppExpr) : Except String ConstInt := do
  let locs := typedLocals.toList.foldl (fun m (k, (qt, v)) =>
    m.insert k (constIntOfEnvQualType env qt v)) ({} : Std.HashMap String ConstInt)
  evalConstTypedWithScope env.toScope [] none locs fuel e

/-- Evaluate an integer/boolean constant expression under `env` with typed locals. -/
def evalConstIntWithTypedLocals (env : ConstEvalEnv)
    (typedLocals : Std.HashMap String (QualType × Int) := {})
    (fuel : Nat := 2048) (e : CppExpr) : Except String Int := do
  pure (← evalConstTypedWithTypedLocals env typedLocals fuel e).val

/-- Evaluate a compile-time integer/boolean constant expression under `env`. -/
public def evalConstInt (env : ConstEvalEnv) (locals : Std.HashMap String Int := {})
    (fuel : Nat := 2048) (e : CppExpr) : Except String Int := do
  let typedLocs := locals.toList.foldl (fun m (k, v) =>
    m.insert k (constIntOfLit v .none true)) ({} : Std.HashMap String ConstInt)
  pure (← evalConstTypedWithScope env.toScope [] none typedLocs fuel e).val

/-- Evaluate `e` as a non-negative compile-time `Nat` dimension/capacity. -/
def evalConstNat (env : ConstEvalEnv) (e : CppExpr) (fuel : Nat := 2048) : Except String Nat := do
  let v ← evalConstInt env {} fuel e
  if v >= 0 then pure v.toNat
  else throw s!"negative compile-time dimension ({v})"

/-! ## Intrinsic C++17 Type Traits (`std::is_*_v`, `cpp0::is_*_v`, `is_*::value`) -/

/-- Structural canonical equality on resolved `QualType`s for `is_same` / `is_same_v`. -/
public partial def constQualEq (env : ConstEvalEnv) (a b : QualType) : Bool :=
  let ra := resolveConstAlias env a
  let rb := resolveConstAlias env b
  ra.isConst == rb.isConst &&
  match ra.ty, rb.ty with
  | .void, .void | .bool, .bool | .f64, .f64 | .auto, .auto | .nullptrTy, .nullptrTy => true
  | .int s1 w1, .int s2 w2 => s1 == s2 && w1 == w2
  | .ptr e1, .ptr e2 | .ref e1, .ref e2 | .rvalRef e1, .rvalRef e2
  | .optional e1, .optional e2 | .span e1, .span e2
  | .uniquePtr e1, .uniquePtr e2 | .boringArray e1, .boringArray e2 => constQualEq env e1 e2
  | .expected o1 e1, .expected o2 e2 => constQualEq env o1 o2 && constQualEq env e1 e2
  | .array e1 n1, .array e2 n2 => n1 == n2 && constQualEq env e1 e2
  | .inplaceVector e1 c1, .inplaceVector e2 c2 => c1 == c2 && constQualEq env e1 e2
  | .tuple ts1, .tuple ts2 =>
    ts1.length == ts2.length && (ts1.zip ts2).all fun (x, y) => constQualEq env x y
  | .fnPtr r1 ps1, .fnPtr r2 ps2 =>
    let nr1 := if r1.isAnyRef then r1 else { r1 with isConst := false }
    let nr2 := if r2.isAnyRef then r2 else { r2 with isConst := false }
    constQualEq env nr1 nr2 && ps1.length == ps2.length &&
      (ps1.zip ps2).all fun (p1, p2) =>
        let np1 := if p1.isAnyRef then p1 else { p1 with isConst := false }
        let np2 := if p2.isAnyRef then p2 else { p2 with isConst := false }
        constQualEq env np1 np2
  | .anonAggregate isU1 f1, .anonAggregate isU2 f2 =>
    isU1 == isU2 && f1.length == f2.length &&
      (f1.zip f2).all fun (a, b) =>
        a.name == b.name && a.bitWidth == b.bitWidth && constQualEq env a.ty b.ty
  | .structTag p1 _, .structTag p2 _
  | .structTag p1 _, .named p2 _
  | .named p1 _, .structTag p2 _
  | .named p1 _, .named p2 _
  | .unionTag p1 _, .unionTag p2 _
  | .unionTag p1 _, .named p2 _
  | .named p1 _, .unionTag p2 _
  | .enumTag p1 _, .enumTag p2 _
  | .enumTag p1 _, .named p2 _
  | .named p1 _, .enumTag p2 _ =>
    p1 == p2
  | _, _ => ra.ty == rb.ty

private def builtinTraitBaseName? (raw : String) (isVarForm : Bool) : Option String :=
  let stem? :=
    if isVarForm then
      if raw.endsWith "_v" then some (raw.dropEnd 2).toString else none
    else some raw
  stem?.bind fun s =>
    match s with
    | "is_same" | "is_const" | "is_pointer" | "is_reference"
    | "is_lvalue_reference" | "is_rvalue_reference" | "is_integral"
    | "is_unsigned" | "is_signed" | "is_void" | "is_floating_point" | "is_array" => some s
    | _ => none

/-- True if `parts` names a C++17 `*_v` variable-template type trait (`std::is_same_v`,
`cpp0::is_pointer_v`, or unqualified `is_const_v`). -/
public def isBuiltinTypeTraitVPath (parts : List String) : Option String :=
  match parts with
  | [nm] | ["std", nm] | ["cpp0", nm] => builtinTraitBaseName? nm true
  | _ => none

/-- Recognize either `std::is_*_v<...>` (`tail == []`) or `std::is_*<...>::value`
(`tail == ["value"]`). -/
public def matchBuiltinTypeTraitPath (parts : List String) (tail : List String) : Option String :=
  if tail.isEmpty then isBuiltinTypeTraitVPath parts
  else if tail == ["value"] then
    match parts with
    | [nm] | ["std", nm] | ["cpp0", nm] => builtinTraitBaseName? nm false
    | _ => none
  else none

/-- Evaluate an intrinsic C++17 type trait `traitName` on normalized `QualType` arguments. -/
public def evalBuiltinTypeTrait (env : ConstEvalEnv) (traitName : String) (args : List QualType) :
    Except String Bool := do
  match traitName, args with
  | "is_same", [a, b] => pure (constQualEq env a b)
  | "is_same", _ =>
    throw s!"type trait 'is_same' expects exactly 2 type arguments, got {args.length}"
  | _, [t] =>
    let rt := resolveConstAlias env t
    match traitName with
    | "is_const" => pure (rt.isConst && !rt.isAnyRef)
    | "is_pointer" => pure (rt.isPtr || (rt.ty matches .fnPtr _ _))
    | "is_reference" => pure rt.isAnyRef
    | "is_lvalue_reference" => pure rt.isRef
    | "is_rvalue_reference" => pure rt.isRValRef
    | "is_integral" =>
      match rt.ty with
      | .bool | .int _ _ => pure true
      | _ => pure false
    | "is_unsigned" =>
      match rt.ty with
      | .bool | .int false _ => pure true
      | _ => pure false
    | "is_signed" =>
      match rt.ty with
      | .int true _ => pure true
      | _ => pure false
    | "is_void" => pure (rt.ty == .void)
    | "is_floating_point" => pure (rt.ty == .f64)
    | "is_array" =>
      match rt.ty with
      | .array _ _ => pure true
      | _ => pure false
    | _ => throw s!"unknown builtin type trait '{traitName}'"
  | _, _ =>
    throw s!"type trait '{traitName}' expects exactly 1 type argument, got {args.length}"

end LeanQbe.T.Frontend.C0.Cpp
