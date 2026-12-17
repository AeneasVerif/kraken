/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.Rep.RcOwned
public import LeanQbe.T.Std.Alloc.Spec.Base
public import LeanQbe.T.Std.Alloc.Spec.Slab
public import LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.Decl
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Environment
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
public import LeanQbe.T.Examples.LeanKernel.Env.WhnfCore

/-!
# Formal Specifications, Pure Models, & Two-Zone Realizations (`LeanKernel/Env/Spec`)

Exact mathematical specification layer for `LK-2c` (`ConstantInfo`, `Declaration`, `Environment`,
pure βδιζ `whnf_core`, `unfold_definition`, and `is_def_eq_core`):
1. **Pure Upstream Models (`4.37.0-nightly-2026-11-08`)**:
   - `LkReducibilityHints`, `LkDefSafety`, `LkQuotKind`, `LkConstantVal`, all 8 `*Val` structures,
     `LkConstInfo` (`0..7`), `LkConstructor`, `LkInductiveType`, `LkDecl` (`0..6`), and `LkEnv`.
2. **Pure βδιζ Reduction & Definitional Equality**:
   - `lkNonGroundMask = 0xFFFFFF0000000000#64`, `lkDataIsGround`, `LkExpr.isGround`,
     `LkExpr.isPropSort`, `lkUnfoldDefnPure`, all `15` upstream kernel `Nat.*` reductions,
     `lkNatLitToCtorPure`, Lean `4.37.0` UTF-8 `lkStrLitToCtorPure` (`String.ofList`),
     `LkWhnfStep`, `LkWhnfRel`, fuel-bounded `lkWhnfPure`, and `LkDefEqRel` (incl. `thmInfo`
     proof-irrelevance).
3. **Two-Zone Separation-Logic Realizations (`LkTwoZoneInv = H_heap ∪ H_persist`)**:
   - Uniform realization predicates for `ReducibilityHints`, `ConstantVal`, all 8 `*Val` structs,
     `LkConstInfo`, `LkDecl`, `LkEnv` open-addressed table (`LkEnvTableInv`), and ground-only
     `LkWhnfCache` (`WhnfCacheInv`) + `LkWhnfCtx`.
4. **Exit-Insensitive (`Spec.XFree`) WP Contracts** for the certified `LK-2c` functions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Env.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Environment
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Env.WhnfCore

public section

/-! ## 1. Pure Models of `ReducibilityHints`, `ConstantInfo`, `Declaration`, & `Environment` -/

/-- Exact model of Lean `4.37.0` `ReducibilityHints`. -/
inductive LkReducibilityHints where
  | opaqueHint
  | abbrevHint
  | regularHint (height : BitVec 32)
  deriving DecidableEq, Repr

/-- Upstream `ReducibilityHints.compare`: `abbrev < regular(higher) < regular(lower) < opaque`. -/
@[expose] def LkReducibilityHints.compare : LkReducibilityHints → LkReducibilityHints → Ordering
  | .abbrevHint, .abbrevHint => .eq
  | .abbrevHint, _ => .lt
  | _, .abbrevHint => .gt
  | .opaqueHint, .opaqueHint => .eq
  | .opaqueHint, _ => .gt
  | _, .opaqueHint => .lt
  | .regularHint h1, .regularHint h2 =>
    if h1.toNat = h2.toNat then .eq
    else if h2.toNat < h1.toNat then .lt
    else .gt

/-- Raw `u32` ordering code matching `lk_rh_compare` (`0 = LT`, `1 = EQ`, `2 = GT`). -/
@[expose] def LkReducibilityHints.ordCode (h1 h2 : LkReducibilityHints) : BitVec 32 :=
  match h1.compare h2 with
  | .lt => 0#32
  | .eq => 1#32
  | .gt => 2#32

@[expose] def LkReducibilityHints.lt (h1 h2 : LkReducibilityHints) : Bool :=
  match h1.compare h2 with
  | .lt => true
  | .eq => false
  | .gt => false

/-- Exact model of Lean `4.37.0` `DefinitionSafety` (`0 = unsafe`, `1 = safe`, `2 = partial`). -/
inductive LkDefSafety where
  | unsafeDef
  | safeDef
  | partialDef
  deriving DecidableEq, Repr

@[expose] def LkDefSafety.toU8 : LkDefSafety → BitVec 8
  | .unsafeDef => 0#8
  | .safeDef => 1#8
  | .partialDef => 2#8

/-- Exact model of Lean `4.37.0` `QuotKind` (`0 = type`, `1 = ctor`, `2 = lift`, `3 = ind`). -/
inductive LkQuotKind where
  | type
  | ctor
  | lift
  | ind
  deriving DecidableEq, Repr

@[expose] def LkQuotKind.toU8 : LkQuotKind → BitVec 8
  | .type => 0#8
  | .ctor => 1#8
  | .lift => 2#8
  | .ind => 3#8

structure LkConstantVal where
  name        : LkName
  levelParams : List LkName
  type        : LkExpr
  deriving DecidableEq, Repr

structure LkAxiomVal where
  toConstantVal : LkConstantVal
  isUnsafe      : Bool
  deriving DecidableEq, Repr

structure LkDefinitionVal where
  toConstantVal : LkConstantVal
  value         : LkExpr
  hints         : LkReducibilityHints
  safety        : LkDefSafety
  all           : List LkName
  deriving DecidableEq, Repr

structure LkTheoremVal where
  toConstantVal : LkConstantVal
  value         : LkExpr
  all           : List LkName
  deriving DecidableEq, Repr

structure LkOpaqueVal where
  toConstantVal : LkConstantVal
  value         : LkExpr
  isUnsafe      : Bool
  all           : List LkName
  deriving DecidableEq, Repr

structure LkQuotVal where
  toConstantVal : LkConstantVal
  kind          : LkQuotKind
  deriving DecidableEq, Repr

structure LkInductiveVal where
  toConstantVal   : LkConstantVal
  numParams       : Nat
  numIndices      : Nat
  all             : List LkName
  ctors           : List LkName
  numNested       : Nat
  isRec           : Bool
  isUnsafe        : Bool
  isImpredicative : Bool := false
  isK             : Bool := false
  hasProjections  : Bool := false
  hasEta          : Bool := false
  hasLargeElim    : Bool := false
  /-- Legacy 4.37.0 model-only field retained for read-only `Spec/` compatibility
  (not serialized in the Lean `4.38.0` binary layout; pinned `false` by `Realizes`). -/
  isReflexive     : Bool := false
  deriving DecidableEq, Repr

structure LkConstructorVal where
  toConstantVal : LkConstantVal
  induct        : LkName
  cidx          : Nat
  numParams     : Nat
  numFields     : Nat
  isUnsafe      : Bool
  deriving DecidableEq, Repr

structure LkRecursorRule where
  ctor    : LkName
  nfields : Nat
  rhs     : LkExpr
  deriving DecidableEq, Repr

structure LkRecursorVal where
  toConstantVal : LkConstantVal
  all           : List LkName
  numParams     : Nat
  numIndices    : Nat
  numMotives    : Nat
  numMinors     : Nat
  rules         : List LkRecursorRule
  k             : Bool
  isUnsafe      : Bool
  deriving DecidableEq, Repr

/-- Pure model of all **8** upstream Lean `4.37.0` `ConstantInfo` constructors (`0..7`). -/
inductive LkConstInfo where
  | axInfo (v : LkAxiomVal)
  | defnInfo (v : LkDefinitionVal)
  | thmInfo (v : LkTheoremVal)
  | opaqueInfo (v : LkOpaqueVal)
  | quotInfo (v : LkQuotVal)
  | inductInfo (v : LkInductiveVal)
  | ctorInfo (v : LkConstructorVal)
  | recInfo (v : LkRecursorVal)
  deriving DecidableEq, Repr

@[expose] def LkConstInfo.kind : LkConstInfo → Nat
  | .axInfo _ => 0
  | .defnInfo _ => 1
  | .thmInfo _ => 2
  | .opaqueInfo _ => 3
  | .quotInfo _ => 4
  | .inductInfo _ => 5
  | .ctorInfo _ => 6
  | .recInfo _ => 7

@[expose] def LkConstInfo.toConstantVal : LkConstInfo → LkConstantVal
  | .axInfo v => v.toConstantVal
  | .defnInfo v => v.toConstantVal
  | .thmInfo v => v.toConstantVal
  | .opaqueInfo v => v.toConstantVal
  | .quotInfo v => v.toConstantVal
  | .inductInfo v => v.toConstantVal
  | .ctorInfo v => v.toConstantVal
  | .recInfo v => v.toConstantVal

@[expose] def LkConstInfo.name (ci : LkConstInfo) : LkName := ci.toConstantVal.name
@[expose] def LkConstInfo.levelParams (ci : LkConstInfo) : List LkName :=
  ci.toConstantVal.levelParams
@[expose] def LkConstInfo.type (ci : LkConstInfo) : LkExpr := ci.toConstantVal.type

/-- Upstream Lean `4.38.0` kernel `src/kernel/declaration.h:474-476`:
`is_definition() || (allow_opaque && (is_theorem() || is_opaque()))`. -/
@[expose] def LkConstInfo.hasValue (ci : LkConstInfo) (allowOpaque : Bool := false) : Bool :=
  match ci with
  | .defnInfo _ => true
  | .thmInfo _ | .opaqueInfo _ => allowOpaque
  | _ => false

@[expose] def LkConstInfo.value? (ci : LkConstInfo) (allowOpaque : Bool := false) :
    Option LkExpr :=
  match ci with
  | .defnInfo v => some v.value
  | .thmInfo v => if allowOpaque then some v.value else none
  | .opaqueInfo v => if allowOpaque then some v.value else none
  | _ => none

@[expose] def LkConstInfo.hints : LkConstInfo → LkReducibilityHints
  | .defnInfo v => v.hints
  | _ => .opaqueHint

@[expose] def LkConstInfo.isUnsafe : LkConstInfo → Bool
  | .axInfo v => v.isUnsafe
  | .defnInfo v => v.safety == .unsafeDef
  | .thmInfo _ => false
  | .opaqueInfo v => v.isUnsafe
  | .quotInfo _ => false
  | .inductInfo v => v.isUnsafe
  | .ctorInfo v => v.isUnsafe
  | .recInfo v => v.isUnsafe

@[expose] def LkConstInfo.isPartial : LkConstInfo → Bool
  | .defnInfo v => v.safety == .partialDef
  | _ => false

@[expose] def LkConstInfo.canUnfold (ci : LkConstInfo) (us : List LkLevel) : Bool :=
  match ci with
  | .defnInfo v => v.toConstantVal.levelParams.length == us.length
  | _ => false

structure LkConstructor where
  name : LkName
  type : LkExpr
  deriving DecidableEq, Repr

structure LkInductiveType where
  name            : LkName
  type            : LkExpr
  ctors           : List LkConstructor
  isImpredicative : Bool := false
  isK             : Bool := false
  hasProjections  : Bool := false
  hasEta          : Bool := false
  hasLargeElim    : Bool := false
  deriving DecidableEq, Repr

/-- Pure model of all **7** upstream Lean `4.37.0` `Declaration` constructors (`0..6`). -/
inductive LkDecl where
  | axDecl (v : LkAxiomVal)
  | defnDecl (v : LkDefinitionVal)
  | thmDecl (v : LkTheoremVal)
  | opaqueDecl (v : LkOpaqueVal)
  | quotDecl
  | mutualDefnDecl (vs : List LkDefinitionVal)
  | inductDecl (lparams : List LkName) (nparams : Nat) (types : List LkInductiveType)
      (isUnsafe : Bool)
  deriving DecidableEq, Repr

/-- Pure model of the kernel `Environment` constant map. -/
structure LkEnv where
  constants  : List (LkName × LkConstInfo) := []
  quotInit   : Bool := false
  trustLevel : Nat := 0
  deriving DecidableEq, Repr

@[expose] def LkEnv.find? (env : LkEnv) (nm : LkName) : Option LkConstInfo :=
  (env.constants.find? (fun p => p.1 == nm)).map Prod.snd

@[expose] def LkEnv.contains (env : LkEnv) (nm : LkName) : Bool :=
  (env.find? nm).isSome

@[expose] def LkEnv.addConst (env : LkEnv) (ci : LkConstInfo) : Option LkEnv :=
  if env.contains ci.name then none
  else some { env with constants := (ci.name, ci) :: env.constants }

@[expose] def LkEnv.setConst (env : LkEnv) (ci : LkConstInfo) : LkEnv :=
  { env with constants := (ci.name, ci) :: env.constants.filter (fun p => p.1 != ci.name) }

@[expose] def LkEnv.erase (env : LkEnv) (nm : LkName) : LkEnv :=
  { env with constants := env.constants.filter (fun p => p.1 != nm) }

@[expose] def LkEnv.findDefn? (env : LkEnv) (nm : LkName) : Option LkDefinitionVal :=
  match env.find? nm with
  | some (.defnInfo v) => some v
  | _ => none

@[expose] def LkEnv.findCtor? (env : LkEnv) (nm : LkName) : Option LkConstructorVal :=
  match env.find? nm with
  | some (.ctorInfo v) => some v
  | _ => none

@[expose] def LkEnv.findThm? (env : LkEnv) (nm : LkName) : Option LkTheoremVal :=
  match env.find? nm with
  | some (.thmInfo v) => some v
  | _ => none

/-! ## 2. Groundness, `NON_GROUND_MASK == 0`, Pure βδιζ `WHNF`, & `is_def_eq` -/

/-- Exact 64-bit mask matching `LK_NON_GROUND_MASK` (`bits 40..63`: `hasFVar | hasExprMVar |
`hasLevelMVar | hasLevelParam | looseBVarRange`). -/
@[expose] def lkNonGroundMask : BitVec 64 := 0xFFFFFF0000000000#64

/-- Cached-header groundness check matching `lk_expr_is_ground`. -/
@[expose] def lkDataIsGround (d : BitVec 64) : Bool :=
  (d &&& lkNonGroundMask) == 0#64

/-- Pure structural groundness predicate (no free vars, no expr/level mvars, no level params,
and no loose bound variables). -/
@[expose] def lkExprIsGround (e : LkExpr) : Bool :=
  !e.structHasFVar && !e.structHasExprMVar && !e.structHasLevelMVar &&
    !e.structHasLevelParam && e.structLooseBVarRange == 0

/-- Pure `Sort 0` (`Prop`) recognizer matching `lk_is_prop_sort`. -/
@[expose] def lkExprIsPropSort : LkExpr → Bool
  | .sort .zero => true
  | _ => false

/-- Exact SplitMix64 mixer matching `lk_hash_u64` in `Runtime/HashMap.lean`. -/
@[expose] def lkHashU64 (x : BitVec 64) : BitVec 64 :=
  let x1 := x ^^^ (x >>> 30)
  let x2 := x1 * 0xbf58476d1ce4e5b9#64
  let x3 := x2 ^^^ (x2 >>> 27)
  let x4 := x3 * 0x94d049bb133111eb#64
  x4 ^^^ (x4 >>> 31)

@[expose] def lkStrName1 (s : String) : LkName :=
  .str .anonymous s.toUTF8.toList

@[expose] def lkStrName2 (s1 s2 : String) : LkName :=
  .str (lkStrName1 s1) s2.toUTF8.toList

/-- Decompose an application spine `(((f a_0) a_1) ... a_{k-1})` into `(f, [a_0, ..., a_{k-1}])`. -/
@[expose] def lkAppSpineAcc : LkExpr → List LkExpr → LkExpr × List LkExpr
  | .app f a, acc => lkAppSpineAcc f (a :: acc)
  | h, acc => (h, acc)

@[expose] def lkAppSpine (e : LkExpr) : LkExpr × List LkExpr :=
  lkAppSpineAcc e []

@[expose] def lkMkAppSpine (h : LkExpr) (args : List LkExpr) : LkExpr :=
  args.foldl LkExpr.app h

/-- Collect up to `n` leading lambda binders from `e`, returning `(count, body)`. -/
@[expose] def lkPeelLams : Nat → LkExpr → Nat × LkExpr
  | 0, e => (0, e)
  | n + 1, .lam _ _ b _ =>
    let (m, body) := lkPeelLams n b
    (m + 1, body)
  | _ + 1, e => (0, e)

@[expose] def lkExprToNat? : LkExpr → Option Nat
  | .lit (.natVal n) => some n
  | .const nm [] => if nm == lkStrName2 "Nat" "zero" then some 0 else none
  | _ => none

@[expose] def lkBoolConst (b : Bool) : LkExpr :=
  .const (lkStrName2 "Bool" (if b then "true" else "false")) []

/-- Pure `nat_lit_to_ctor`: `0 ↦ Nat.zero`, `n + 1 ↦ Nat.succ n`. -/
@[expose] def lkNatLitToCtorPure : Nat → LkExpr
  | 0 => .const (lkStrName2 "Nat" "zero") []
  | n + 1 => .app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal n))

/-- Decode UTF-8 bytes into Unicode scalar code points (matching `utf8.cpp:74-118` and
`lk_str_lit_to_ctor`: validates continuation bytes, overlongs, surrogates, and `<= 0x10FFFF`,
falling back to 1 raw byte on invalid sequences). -/
@[expose] def lkUtf8CodePoints : List UInt8 → List Nat
  | [] => []
  | b0 :: rest =>
    if (b0 &&& 0x80) == 0 then
      b0.toNat :: lkUtf8CodePoints rest
    else if (b0 &&& 0xE0) == 0xC0 then
      match rest with
      | b1 :: r1 =>
        let c := (((b0 &&& 0x1F).toNat) <<< 6) ||| (b1 &&& 0x3F).toNat
        if (b1 &&& 0xC0) == 0x80 && 0x80 ≤ c then
          c :: lkUtf8CodePoints r1
        else
          b0.toNat :: lkUtf8CodePoints (b1 :: r1)
      | [] => [b0.toNat]
    else if (b0 &&& 0xF0) == 0xE0 then
      match rest with
      | b1 :: b2 :: r2 =>
        let c := (((b0 &&& 0x0F).toNat) <<< 12) ||| (((b1 &&& 0x3F).toNat) <<< 6) |||
          (b2 &&& 0x3F).toNat
        if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 &&
            0x800 ≤ c && (c < 0xD800 || 0xDFFF < c) then
          c :: lkUtf8CodePoints r2
        else
          b0.toNat :: lkUtf8CodePoints (b1 :: b2 :: r2)
      | rest' => b0.toNat :: lkUtf8CodePoints rest'
    else if (b0 &&& 0xF8) == 0xF0 then
      match rest with
      | b1 :: b2 :: b3 :: r3 =>
        let c := (((b0 &&& 0x07).toNat) <<< 18) ||| (((b1 &&& 0x3F).toNat) <<< 12) |||
          (((b2 &&& 0x3F).toNat) <<< 6) ||| (b3 &&& 0x3F).toNat
        if (b1 &&& 0xC0) == 0x80 && (b2 &&& 0xC0) == 0x80 && (b3 &&& 0xC0) == 0x80 &&
            0x10000 ≤ c && c ≤ 0x10FFFF then
          c :: lkUtf8CodePoints r3
        else
          b0.toNat :: lkUtf8CodePoints (b1 :: b2 :: b3 :: r3)
      | rest' => b0.toNat :: lkUtf8CodePoints rest'
    else
      b0.toNat :: lkUtf8CodePoints rest
termination_by xs => xs.length

/-- Lean `4.37.0` `string_lit_to_ctor`: `String.ofList [Char.ofNat cp_0, ...]`. -/
@[expose] def lkStrLitToCtorPure (bs : List UInt8) : LkExpr :=
  let charC := LkExpr.const (lkStrName1 "Char") []
  let nilC := LkExpr.app (.const (lkStrName2 "List" "nil") [.zero]) charC
  let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero]) charC
  let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
  let xs := (lkUtf8CodePoints bs).foldr
    (fun cp acc => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) acc) nilC
  .app (.const (lkStrName2 "String" "ofList") []) xs

/-- Exact LP64 `nat_size_in_bytes` matching Lean `4.37.0` (`8` B for small `Nat`, `limbs * 8` B
for `LkMpz`). -/
@[expose] def lkNatSizeInBytesPure (n : Nat) : Nat :=
  if n < 2 ^ 63 then 8 else ((Nat.log2 n) / 64 + 1) * 8

/-- Recognizer for the unary kernel `Nat.*` reduction (`Nat.succ`). -/
@[expose] def lkIsNatUnaryOp (nm : LkName) : Bool :=
  nm == lkStrName2 "Nat" "succ"

/-- Recognizer for the 14 binary kernel `Nat.*` reductions. -/
@[expose] def lkIsNatBinOp (nm : LkName) : Bool :=
  nm == lkStrName2 "Nat" "add" || nm == lkStrName2 "Nat" "sub" ||
  nm == lkStrName2 "Nat" "mul" || nm == lkStrName2 "Nat" "div" ||
  nm == lkStrName2 "Nat" "mod" || nm == lkStrName2 "Nat" "gcd" ||
  nm == lkStrName2 "Nat" "pow" || nm == lkStrName2 "Nat" "beq" ||
  nm == lkStrName2 "Nat" "ble" || nm == lkStrName2 "Nat" "land" ||
  nm == lkStrName2 "Nat" "lor" || nm == lkStrName2 "Nat" "xor" ||
  nm == lkStrName2 "Nat" "shiftLeft" || nm == lkStrName2 "Nat" "shiftRight"

/-- Pure kernel reduction for all **15** upstream `Nat.*` operations (with `4.37.0`
`UINT_MAX` and `128 MB` size-in-bytes bounds for `pow` and `shiftLeft`). -/
@[expose] def lkReduceNatOpPure (nm : LkName) (args : List LkExpr) : Option LkExpr :=
  match args with
  | [a] =>
    if nm == lkStrName2 "Nat" "succ" then
      (lkExprToNat? a).map (fun n => .lit (.natVal (n + 1)))
    else none
  | [a, b] =>
    match lkExprToNat? a, lkExprToNat? b with
    | some na, some nb =>
      if nm == lkStrName2 "Nat" "add" then some (.lit (.natVal (na + nb)))
      else if nm == lkStrName2 "Nat" "sub" then some (.lit (.natVal (na - nb)))
      else if nm == lkStrName2 "Nat" "mul" then some (.lit (.natVal (na * nb)))
      else if nm == lkStrName2 "Nat" "div" then some (.lit (.natVal (na / nb)))
      else if nm == lkStrName2 "Nat" "mod" then some (.lit (.natVal (na % nb)))
      else if nm == lkStrName2 "Nat" "gcd" then some (.lit (.natVal (Nat.gcd na nb)))
      else if nm == lkStrName2 "Nat" "pow" then
        if nb ≤ 0xFFFFFFFF && (nb == 0 || na ≤ 1 || lkNatSizeInBytesPure na ≤ 134217728 / nb) then
          some (.lit (.natVal (na ^ nb)))
        else none
      else if nm == lkStrName2 "Nat" "beq" then some (lkBoolConst (na == nb))
      else if nm == lkStrName2 "Nat" "ble" then some (lkBoolConst (na ≤ nb))
      else if nm == lkStrName2 "Nat" "land" then some (.lit (.natVal (na &&& nb)))
      else if nm == lkStrName2 "Nat" "lor" then some (.lit (.natVal (na ||| nb)))
      else if nm == lkStrName2 "Nat" "xor" then some (.lit (.natVal (na ^^^ nb)))
      else if nm == lkStrName2 "Nat" "shiftLeft" then
        if na == 0 then some (.lit (.natVal 0))
        else if nb ≤ 0xFFFFFFFF && lkNatSizeInBytesPure na + nb / 8 < 134217728 then
          some (.lit (.natVal (na <<< nb)))
        else none
      else if nm == lkStrName2 "Nat" "shiftRight" then some (.lit (.natVal (na >>> nb)))
      else none
    | _, _ => none
  | _ => none

/-- Pure δ-unfolding matching `lk_unfold_definition` (`defnInfo` and `thmInfo`). -/
@[expose] def lkUnfoldDefnPure (env : LkEnv) (e : LkExpr) : Option LkExpr :=
  match lkAppSpine e with
  | (.const nm us, args) =>
    match env.findDefn? nm with
    | some dv =>
      if dv.toConstantVal.levelParams.length == us.length then
        let inst := dv.value.instantiateLParamsPure dv.toConstantVal.levelParams us
        some (lkMkAppSpine inst args)
      else none
    | none =>
      match env.findThm? nm with
      | some tv =>
        if tv.toConstantVal.levelParams.length == us.length then
          let inst := tv.value.instantiateLParamsPure tv.toConstantVal.levelParams us
          some (lkMkAppSpine inst args)
        else none
      | none => none
  | _ => none

/-- Pure single-step βδιζ + `mdata` + `proj` + kernel `Nat.*` reduction relation. -/
inductive LkWhnfStep (env : LkEnv) : LkExpr → LkExpr → Prop where
  | mdata (md : LkMData) (e : LkExpr) :
      LkWhnfStep env (.mdata md e) e
  | zeta (n : LkName) (ty val body : LkExpr) (nd : Bool) :
      LkWhnfStep env (.letE n ty val body nd) (body.instantiatePure 0 [val] false)
  | beta (n : LkName) (ty body arg : LkExpr) (bi : LkBinderInfo) :
      LkWhnfStep env (.app (.lam n ty body bi) arg) (body.instantiatePure 0 [arg] false)
  | betaMany (lamExpr body : LkExpr) (args : List LkExpr) (m : Nat) :
      0 < m → m ≤ args.length → lkPeelLams args.length lamExpr = (m, body) →
      LkWhnfStep env (lkMkAppSpine lamExpr args)
        (lkMkAppSpine (body.instantiatePure 0 (args.take m) true) (args.drop m))
  | delta (e e' : LkExpr) :
      lkUnfoldDefnPure env e = some e' →
      LkWhnfStep env e e'
  | proj (sn : LkName) (idx : Nat) (ctorNm : LkName) (us : List LkLevel)
      (args : List LkExpr) (cv : LkConstructorVal) (fld : LkExpr) :
      env.findCtor? ctorNm = some cv →
      cv.induct = sn → idx < cv.numFields → args.length = cv.numParams + cv.numFields →
      args[cv.numParams + idx]? = some fld →
      LkWhnfStep env (.proj sn idx (lkMkAppSpine (.const ctorNm us) args)) fld
  | projStr (sn : LkName) (idx : Nat) (bs : List UInt8) :
      LkWhnfStep env (.proj sn idx (.lit (.strVal bs)))
        (.proj sn idx (lkStrLitToCtorPure bs))
  | natOp (nm : LkName) (args : List LkExpr) (r : LkExpr) :
      lkReduceNatOpPure nm args = some r →
      LkWhnfStep env (lkMkAppSpine (.const nm []) args) r
  | appHead (f f' a : LkExpr) :
      LkWhnfStep env f f' → LkWhnfStep env (.app f a) (.app f' a)
  | projArg (sn : LkName) (idx : Nat) (e e' : LkExpr) :
      LkWhnfStep env e e' → LkWhnfStep env (.proj sn idx e) (.proj sn idx e')
  | natArg1 (nm : LkName) (a a' : LkExpr) :
      lkIsNatUnaryOp nm = true →
      LkWhnfStep env a a' → LkWhnfStep env (.app (.const nm []) a) (.app (.const nm []) a')
  | natArg2L (nm : LkName) (a a' b : LkExpr) :
      lkIsNatBinOp nm = true →
      LkWhnfStep env a a' →
      LkWhnfStep env (.app (.app (.const nm []) a) b) (.app (.app (.const nm []) a') b)
  | natArg2R (nm : LkName) (a b b' : LkExpr) :
      lkIsNatBinOp nm = true →
      LkWhnfStep env b b' →
      LkWhnfStep env (.app (.app (.const nm []) a) b) (.app (.app (.const nm []) a) b')

/-- Multi-step βδιζ weak-head reduction (`LkWhnfRel env e e'`). -/
inductive LkWhnfRel (env : LkEnv) : LkExpr → LkExpr → Prop where
  | refl (e : LkExpr) : LkWhnfRel env e e
  | step {a b c : LkExpr} : LkWhnfStep env a b → LkWhnfRel env b c → LkWhnfRel env a c

/-- Executable fuel-bounded pure βδιζ `whnf_core` model (proved sound w.r.t. `LkWhnfRel`). -/
@[expose] def lkWhnfPure (env : LkEnv) : Nat → LkExpr → LkExpr
  | 0, e => e
  | fuel + 1, e =>
    match e with
    | .mdata _ inner => lkWhnfPure env fuel inner
    | .letE _ _ val body _ => lkWhnfPure env fuel (body.instantiatePure 0 [val] false)
    | .const _ _ =>
      match lkUnfoldDefnPure env e with
      | some e' => lkWhnfPure env fuel e'
      | none => e
    | .proj sn idx se =>
      let se' := lkWhnfPure env fuel se
      match se' with
      | .lit (.strVal bs) => lkWhnfPure env fuel (.proj sn idx (lkStrLitToCtorPure bs))
      | _ =>
        match lkAppSpine se' with
        | (.const cnm _, args) =>
          match env.findCtor? cnm with
          | some cv =>
            if cv.induct == sn && idx < cv.numFields &&
                args.length == cv.numParams + cv.numFields then
              match args[cv.numParams + idx]? with
              | some fld => lkWhnfPure env fuel fld
              | none => .proj sn idx se
            else .proj sn idx se
          | none => .proj sn idx se
        | _ => .proj sn idx se
    | .app _ _ =>
      let (hd, args) := lkAppSpine e
      let hd' := lkWhnfPure env fuel hd
      match hd' with
      | .lam _ _ _ _ =>
        let (m, body) := lkPeelLams args.length hd'
        if 0 < m then
          let next := lkMkAppSpine (body.instantiatePure 0 (args.take m) true) (args.drop m)
          lkWhnfPure env fuel next
        else lkMkAppSpine hd' args
      | .const nm [] =>
        if lkIsNatUnaryOp nm then
          match args with
          | [a] =>
            let a' := lkWhnfPure env fuel a
            match lkReduceNatOpPure nm [a'] with
            | some r => r
            | none => .app hd' a
          | _ =>
            match lkUnfoldDefnPure env (lkMkAppSpine hd' args) with
            | some u => lkWhnfPure env fuel u
            | none => lkMkAppSpine hd' args
        else if args.length == 2 && lkIsNatBinOp nm then
          match args with
          | [a, b] =>
            let a' := lkWhnfPure env fuel a
            match lkExprToNat? a' with
            | some _ =>
              let b' := lkWhnfPure env fuel b
              match lkReduceNatOpPure nm [a', b'] with
              | some r => r
              | none =>
                let orig := .app (.app hd' a) b
                match lkUnfoldDefnPure env orig with
                | some u => lkWhnfPure env fuel u
                | none => orig
            | none =>
              let orig := .app (.app hd' a) b
              match lkUnfoldDefnPure env orig with
              | some u => lkWhnfPure env fuel u
              | none => orig
          | _ => lkMkAppSpine hd' args
        else
          match lkUnfoldDefnPure env (lkMkAppSpine hd' args) with
          | some u => lkWhnfPure env fuel u
          | none => lkMkAppSpine hd' args
      | .const _ _ =>
        match lkUnfoldDefnPure env (lkMkAppSpine hd' args) with
        | some u => lkWhnfPure env fuel u
        | none => lkMkAppSpine hd' args
      | _ => lkMkAppSpine hd' args
    | _ => e

/-- Level equivalence matching upstream `Lean.Level.isEquiv` and `lk_level_is_equivalent`. -/
@[expose] def lkLevelEquiv (u v : LkLevel) : Bool :=
  u == v || u.normalize == v.normalize

@[expose] def lkLevelListEquiv : List LkLevel → List LkLevel → Bool
  | [], [] => true
  | u :: us, v :: vs => lkLevelEquiv u v && lkLevelListEquiv us vs
  | _, _ => false

/-- `∀`-telescope peeling matching `lk_known_proof_type`'s `is_prop` guard: after βδιζ-WHNF
instantiating one `∀` binder per argument, the remaining type WHNFs to `Sort 0`. -/
inductive LkPiPeelsToProp (env : LkEnv) : LkExpr → List LkExpr → Prop where
  | done {ty : LkExpr} : LkWhnfRel env ty (.sort .zero) → LkPiPeelsToProp env ty []
  | step {ty d b : LkExpr} {n : LkName} {bi : LkBinderInfo} {a : LkExpr} {as : List LkExpr} :
      LkWhnfRel env ty (.forallE n d b bi) →
      LkPiPeelsToProp env (b.instantiatePure 0 [a] false) as →
      LkPiPeelsToProp env ty (a :: as)

/-- Upstream `is_prop(T)` (`whnf(infer_type(T)) == Sort 0`) restricted to constant-headed `T`
(the only shape `lk_known_proof_type` accepts; every other shape is conservatively non-`Prop`). -/
@[expose] def LkTypeIsProp (env : LkEnv) (T : LkExpr) : Prop :=
  ∃ (c : LkName) (us : List LkLevel) (args : List LkExpr) (ci : LkConstInfo),
    lkAppSpine T = (.const c us, args) ∧ env.find? c = some ci ∧
    ci.levelParams.length = us.length ∧
    LkPiPeelsToProp env (ci.type.instantiateLParamsPure ci.levelParams us) args

/-- Conservative syntactic guard for λ-η heads: rejects `Sort`, `ForallE`, and `Lit`, which can
never inhabit a function type `∀ x : ty, _`. In full kernel typing (`try_eta_expansion_core`),
η is additionally checked against `whnf(infer_type(f))` being a `forallE`. -/
@[expose] def lkMayHaveFunType : LkExpr → Bool
  | .sort _ | .forallE _ _ _ _ | .lit _ => false
  | _ => true

/-- Pure definitional-equality relation matching `lk_is_def_eq_core` (βδιζ WHNF, `eqv`,
`Sort`/`Const`/`App`/`Lam`/`ForallE`/`Proj` congruence, typed λ-η, `Nat`/`String` literal
conversion, and `Prop`-guarded `thmInfo` proof-irrelevance). -/
inductive LkDefEqRel (env : LkEnv) : LkExpr → LkExpr → Prop where
  | refl (e : LkExpr) : LkDefEqRel env e e
  | symm {a b : LkExpr} : LkDefEqRel env a b → LkDefEqRel env b a
  | trans {a b c : LkExpr} : LkDefEqRel env a b → LkDefEqRel env b c → LkDefEqRel env a c
  | eqv {a b : LkExpr} : a.eqv b = true → LkDefEqRel env a b
  | whnfL {a a' b : LkExpr} : LkWhnfRel env a a' → LkDefEqRel env a' b → LkDefEqRel env a b
  | whnfR {a b b' : LkExpr} : LkWhnfRel env b b' → LkDefEqRel env a b' → LkDefEqRel env a b
  | sort {u v : LkLevel} : lkLevelEquiv u v = true → LkDefEqRel env (.sort u) (.sort v)
  | const {nm : LkName} {us vs : List LkLevel} :
      lkLevelListEquiv us vs = true → LkDefEqRel env (.const nm us) (.const nm vs)
  | app {f1 f2 a1 a2 : LkExpr} :
      LkDefEqRel env f1 f2 → LkDefEqRel env a1 a2 → LkDefEqRel env (.app f1 a1) (.app f2 a2)
  | lam {n1 n2 : LkName} {t1 t2 b1 b2 : LkExpr} {bi1 bi2 : LkBinderInfo} :
      LkDefEqRel env t1 t2 → LkDefEqRel env b1 b2 →
      LkDefEqRel env (.lam n1 t1 b1 bi1) (.lam n2 t2 b2 bi2)
  | forallE {n1 n2 : LkName} {t1 t2 b1 b2 : LkExpr} {bi1 bi2 : LkBinderInfo} :
      LkDefEqRel env t1 t2 → LkDefEqRel env b1 b2 →
      LkDefEqRel env (.forallE n1 t1 b1 bi1) (.forallE n2 t2 b2 bi2)
  | natLit (n : Nat) : LkDefEqRel env (.lit (.natVal n)) (lkNatLitToCtorPure n)
  | strLit (bs : List UInt8) : LkDefEqRel env (.lit (.strVal bs)) (lkStrLitToCtorPure bs)
  | proj {s : LkName} {idx : Nat} {e1 e2 : LkExpr} :
      LkDefEqRel env e1 e2 → LkDefEqRel env (.proj s idx e1) (.proj s idx e2)
  /-- Typed λ-η (`fun x : ty => f x ≡ lower(f, 1, 1)` when `¬hasLooseBVar f 0` and
  `lkMayHaveFunType f = true`, modeling `type_checker.cpp:try_eta_expansion_core`). -/
  | eta {n : LkName} {ty f : LkExpr} {bi : LkBinderInfo} :
      f.hasLooseBVar 0 = false →
      lkMayHaveFunType f = true →
      LkDefEqRel env (.lam n ty (.app f (.bvar 0)) bi) (f.lowerLooseBVarsPure 1 1)
  | proofIrrel {n1 n2 : LkName} {us1 us2 : List LkLevel} {tv1 tv2 : LkTheoremVal} :
      env.findThm? n1 = some tv1 → env.findThm? n2 = some tv2 →
      tv1.toConstantVal.levelParams.length = us1.length →
      tv2.toConstantVal.levelParams.length = us2.length →
      LkTypeIsProp env
        (tv1.toConstantVal.type.instantiateLParamsPure tv1.toConstantVal.levelParams us1) →
      LkDefEqRel env
        (tv1.toConstantVal.type.instantiateLParamsPure tv1.toConstantVal.levelParams us1)
        (tv2.toConstantVal.type.instantiateLParamsPure tv2.toConstantVal.levelParams us2) →
      LkDefEqRel env (.const n1 us1) (.const n2 us2)

/-! ## 3. Two-Zone (`H_heap ∪ H_persist`) `Realizes` Predicates & Table Invariants -/

/-- Exact two-zone realization of `ReducibilityHints`:
`opaque = box(0) = 1`, `abbrev = box(1) = 3`, `regular(h) = ctor(2, 0, 4)`. -/
@[expose] def LkReducibilityHints.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkReducibilityHints → BitVec 64 → Prop
  | .opaqueHint, p => p = 1#64
  | .abbrevHint, p => p = 3#64
  | .regularHint h, p => LkTwoZoneCtor H P p 2 [] (scalarToBytes i32 h)

@[expose] def LkConstantVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkConstantVal → BitVec 64 → Prop
  | ⟨nm, lps, ty⟩, p =>
    ∃ np lp tp : BitVec 64,
      LkTwoZoneCtor H P p 0 [np, lp, tp] [] ∧
      nm.Realizes H P np ∧ LkListRealizes H P (LkName.Realizes H P) lps lp ∧ ty.Realizes H P tp

@[expose] def LkAxiomVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkAxiomVal → BitVec 64 → Prop
  | ⟨cv, isu⟩, p =>
    ∃ cvp : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp] [if isu then 1 else 0] ∧ cv.Realizes H P cvp

@[expose] def LkDefinitionVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkDefinitionVal → BitVec 64 → Prop
  | ⟨cv, val, hints, safety, all⟩, p =>
    ∃ cvp vp hp ap : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp, vp, hp, ap] [safety.toU8.toNat.toUInt8] ∧
      cv.Realizes H P cvp ∧ val.Realizes H P vp ∧ hints.Realizes H P hp ∧
      LkListRealizes H P (LkName.Realizes H P) all ap

@[expose] def LkTheoremVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkTheoremVal → BitVec 64 → Prop
  | ⟨cv, val, all⟩, p =>
    ∃ cvp vp ap : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp, vp, ap] [] ∧
      cv.Realizes H P cvp ∧ val.Realizes H P vp ∧
      LkListRealizes H P (LkName.Realizes H P) all ap

@[expose] def LkOpaqueVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkOpaqueVal → BitVec 64 → Prop
  | ⟨cv, val, isu, all⟩, p =>
    ∃ cvp vp ap : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp, vp, ap] [if isu then 1 else 0] ∧
      cv.Realizes H P cvp ∧ val.Realizes H P vp ∧
      LkListRealizes H P (LkName.Realizes H P) all ap

@[expose] def LkQuotVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkQuotVal → BitVec 64 → Prop
  | ⟨cv, kind⟩, p =>
    ∃ cvp : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp] [kind.toU8.toNat.toUInt8] ∧ cv.Realizes H P cvp

@[expose] def LkInductiveVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkInductiveVal → BitVec 64 → Prop
  | ⟨cv, np, ni, all, ctors, nn, ir, iu, imp, ik, hp, he, hle, irefl⟩, p =>
    irefl = false ∧
    ∃ cvp npp nip ap cp nnp : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp, npp, nip, ap, cp, nnp]
        [if ir then 1 else 0, if iu then 1 else 0,
         if imp then 1 else 0, if ik then 1 else 0,
         if hp then 1 else 0, if he then 1 else 0,
         if hle then 1 else 0] ∧
      cv.Realizes H P cvp ∧ LkNatTwoZone H P npp np ∧ LkNatTwoZone H P nip ni ∧
      LkListRealizes H P (LkName.Realizes H P) all ap ∧
      LkListRealizes H P (LkName.Realizes H P) ctors cp ∧ LkNatTwoZone H P nnp nn

@[expose] def LkConstructorVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkConstructorVal → BitVec 64 → Prop
  | ⟨cv, ind, cidx, np, nf, iu⟩, p =>
    ∃ cvp ip cip npp nfp : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp, ip, cip, npp, nfp] [if iu then 1 else 0] ∧
      cv.Realizes H P cvp ∧ ind.Realizes H P ip ∧ LkNatTwoZone H P cip cidx ∧
      LkNatTwoZone H P npp np ∧ LkNatTwoZone H P nfp nf

@[expose] def LkRecursorRule.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkRecursorRule → BitVec 64 → Prop
  | ⟨ctor, nf, rhs⟩, p =>
    ∃ cp nfp rp : BitVec 64,
      LkTwoZoneCtor H P p 0 [cp, nfp, rp] [] ∧
      ctor.Realizes H P cp ∧ LkNatTwoZone H P nfp nf ∧ rhs.Realizes H P rp

@[expose] def LkRecursorVal.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkRecursorVal → BitVec 64 → Prop
  | ⟨cv, all, np, ni, nm, nmin, rules, k, iu⟩, p =>
    ∃ cvp ap npp nip nmp nminp rp : BitVec 64,
      LkTwoZoneCtor H P p 0 [cvp, ap, npp, nip, nmp, nminp, rp]
        [if k then 1 else 0, if iu then 1 else 0] ∧
      cv.Realizes H P cvp ∧ LkListRealizes H P (LkName.Realizes H P) all ap ∧
      LkNatTwoZone H P npp np ∧ LkNatTwoZone H P nip ni ∧
      LkNatTwoZone H P nmp nm ∧ LkNatTwoZone H P nminp nmin ∧
      LkListRealizes H P (LkRecursorRule.Realizes H P) rules rp

/-- Exact two-zone realization of all **8** `ConstantInfo` constructors (`0..7`). -/
@[expose] def LkConstInfo.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkConstInfo → BitVec 64 → Prop
  | .axInfo v, p => ∃ vp, LkTwoZoneCtor H P p 0 [vp] [] ∧ v.Realizes H P vp
  | .defnInfo v, p => ∃ vp, LkTwoZoneCtor H P p 1 [vp] [] ∧ v.Realizes H P vp
  | .thmInfo v, p => ∃ vp, LkTwoZoneCtor H P p 2 [vp] [] ∧ v.Realizes H P vp
  | .opaqueInfo v, p => ∃ vp, LkTwoZoneCtor H P p 3 [vp] [] ∧ v.Realizes H P vp
  | .quotInfo v, p => ∃ vp, LkTwoZoneCtor H P p 4 [vp] [] ∧ v.Realizes H P vp
  | .inductInfo v, p => ∃ vp, LkTwoZoneCtor H P p 5 [vp] [] ∧ v.Realizes H P vp
  | .ctorInfo v, p => ∃ vp, LkTwoZoneCtor H P p 6 [vp] [] ∧ v.Realizes H P vp
  | .recInfo v, p => ∃ vp, LkTwoZoneCtor H P p 7 [vp] [] ∧ v.Realizes H P vp

@[expose] def LkConstructor.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkConstructor → BitVec 64 → Prop
  | ⟨nm, ty⟩, p =>
    ∃ np tp : BitVec 64,
      LkTwoZoneCtor H P p 0 [np, tp] [] ∧ nm.Realizes H P np ∧ ty.Realizes H P tp

@[expose] def LkInductiveType.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkInductiveType → BitVec 64 → Prop
  | ⟨nm, ty, cs, imp, ik, hp, he, hle⟩, p =>
    ∃ np tp cp : BitVec 64,
      LkTwoZoneCtor H P p 0 [np, tp, cp]
        [if imp then 1 else 0, if ik then 1 else 0,
         if hp then 1 else 0, if he then 1 else 0,
         if hle then 1 else 0] ∧
      nm.Realizes H P np ∧ ty.Realizes H P tp ∧
      LkListRealizes H P (LkConstructor.Realizes H P) cs cp

/-- Exact two-zone realization of all **7** `Declaration` constructors (`0..6`). -/
@[expose] def LkDecl.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkDecl → BitVec 64 → Prop
  | .axDecl v, p => ∃ vp, LkTwoZoneCtor H P p 0 [vp] [] ∧ v.Realizes H P vp
  | .defnDecl v, p => ∃ vp, LkTwoZoneCtor H P p 1 [vp] [] ∧ v.Realizes H P vp
  | .thmDecl v, p => ∃ vp, LkTwoZoneCtor H P p 2 [vp] [] ∧ v.Realizes H P vp
  | .opaqueDecl v, p => ∃ vp, LkTwoZoneCtor H P p 3 [vp] [] ∧ v.Realizes H P vp
  | .quotDecl, p => p = 9#64
  | .mutualDefnDecl vs, p =>
    ∃ vp, LkTwoZoneCtor H P p 5 [vp] [] ∧
      LkListRealizes H P (LkDefinitionVal.Realizes H P) vs vp
  | .inductDecl lps np tys iu, p =>
    ∃ lp npp tp : BitVec 64,
      LkTwoZoneCtor H P p 6 [lp, npp, tp] [if iu then 1 else 0] ∧
      LkListRealizes H P (LkName.Realizes H P) lps lp ∧
      LkNatTwoZone H P npp np ∧
      LkListRealizes H P (LkInductiveType.Realizes H P) tys tp

/-! ### `LkEnv` & `LkWhnfCache` / `LkWhnfCtx` Memory Layouts & Table Invariants -/

structure LkEnvEntryVal where
  name  : BitVec 64
  hash  : BitVec 64
  cinfo : BitVec 64
  state : BitVec 64
  deriving DecidableEq, Repr

@[expose] def LkEnvEntryVal.atPtr (p : BitVec 64) (e : LkEnvEntryVal) : Mem 64 → Prop :=
  cell64 p e.name ⋆ cell64 (p + 8#64) e.hash ⋆ cell64 (p + 16#64) e.cinfo ⋆
  cell64 (p + 24#64) e.state

@[expose] def lkEnvEntriesMem (base : BitVec 64) : List LkEnvEntryVal → Mem 64 → Prop
  | [] => emp
  | e :: es => e.atPtr base ⋆ lkEnvEntriesMem (base + 32#64) es

/-- Spatial layout of the first `40` B of `LkEnv` (`48` B; `version` cell at `+40`). -/
@[expose] def lkEnvStructMem (p : BitVec 64) (entries cap len tomb : BitVec 64)
    (quotInit trustLevel : BitVec 32) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
  cell64 (p + 24#64) tomb ⋆ cell (t := i32) (p + 32#64) quotInit ⋆
  cell (t := i32) (p + 36#64) trustLevel

/-- Soundness invariant linking an open-addressed `LkEnvEntryVal` table to pure `LkEnv` under
two-zone `(H, P)`: every used slot holds a valid `(Name, ConstantInfo)` pair whose cached hash
matches `nm.hash` and whose binding matches `env.find? nm = some ci`. -/
@[expose] def LkEnvTableInv (H : LkHeapMap) (P : LkPersistMap) (env : LkEnv)
    (slots : List LkEnvEntryVal) : Prop :=
  ∀ ent ∈ slots, ent.state = 1#64 →
    ∃ (nm : LkName) (ci : LkConstInfo),
      nm.Realizes H P ent.name ∧ ent.hash = nm.hash ∧
      ci.Realizes H P ent.cinfo ∧ ci.name = nm ∧ env.find? nm = some ci

structure LkWhnfEntryVal where
  key   : BitVec 64
  val   : BitVec 64
  state : BitVec 64
  deriving DecidableEq, Repr

@[expose] def LkWhnfEntryVal.atPtr (p : BitVec 64) (e : LkWhnfEntryVal) : Mem 64 → Prop :=
  cell64 p e.key ⋆ cell64 (p + 8#64) e.val ⋆ cell64 (p + 16#64) e.state

@[expose] def lkWhnfEntriesMem (base : BitVec 64) : List LkWhnfEntryVal → Mem 64 → Prop
  | [] => emp
  | e :: es => e.atPtr base ⋆ lkWhnfEntriesMem (base + 24#64) es

/-- Spatial layout of `LkWhnfCache` (`24` B). -/
@[expose] def lkWhnfCacheMem (p : BitVec 64) (entries cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

/-- Spatial layout of `LkPtrPairSet` (`24` B). -/
@[expose] def lkPtrPairSetMem (p : BitVec 64) (entries cap len : BitVec 64) : Mem 64 → Prop :=
  cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len

/-- Spatial layout of `LkWhnfCtx` (`96` B). -/
@[expose] def lkWhnfCtxMem (p envPtr wcEnt wcCap wcLen dcEnt dcCap dcLen fuel : BitVec 64)
    (lastErr useCache proofIrrel cachedPi : BitVec 32)
    (cachedEnv cachedVer : BitVec 64) : Mem 64 → Prop :=
  cell64 p envPtr ⋆
  lkWhnfCacheMem (p + 8#64) wcEnt wcCap wcLen ⋆
  lkPtrPairSetMem (p + 32#64) dcEnt dcCap dcLen ⋆
  cell64 (p + 56#64) fuel ⋆
  cell (t := i32) (p + 64#64) lastErr ⋆
  cell (t := i32) (p + 68#64) useCache ⋆
  cell (t := i32) (p + 72#64) proofIrrel ⋆
  cell (t := i32) (p + 76#64) cachedPi ⋆
  cell64 (p + 80#64) cachedEnv ⋆
  cell64 (p + 88#64) cachedVer

/-- Pure linear-probe lookup matching `lk_whnf_cache_lookup` on a table of size `cap`. -/
@[expose] def lkWhnfProbeLookup (slots : List LkWhnfEntryVal) (mask : Nat)
    (key : BitVec 64) (idx : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | fuel + 1 =>
    match slots[idx]? with
    | none => 0#64
    | some ent =>
      if ent.state = 0#64 then 0#64
      else if ent.state = 1#64 ∧ ent.key = key then ent.val
      else lkWhnfProbeLookup slots mask key ((idx + 1) &&& mask) fuel

/-- Ground-only soundness invariant for `LkWhnfCache` under two-zone `(H_in, P)` and `(H_out, P)`:
every used entry maps a **ground** expression (`lkExprIsGround e = true`) to a valid
`LkWhnfRel env` reduct! -/
@[expose] def WhnfCacheInv (env : LkEnv) (H_in H_out : LkHeapMap) (P : LkPersistMap)
    (slots : List LkWhnfEntryVal) : Prop :=
  ∀ ent ∈ slots, ent.state = 1#64 →
    ∃ e e' : LkExpr,
      lkExprIsGround e = true ∧
      e.Realizes H_in P ent.key ∧
      e'.Realizes H_out P ent.val ∧
      LkWhnfRel env e e'

/-! ## 4. Exit-Insensitive (`Spec.XFree`) WP Function Contracts -/

@[expose] def lkCtorGetU32Spec : Spec [i64, i32] [i32] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkCtorSetU32Spec : Spec [i64, i32, i32] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell (t := i32) (o + 8#64 + off.setWidth 64) v ⋆ R) m' → Q () m'

@[expose] def lkRhOpaqueSpec : Spec [] [i64] :=
  fun () m Q _ => Q (1#64, ()) m

@[expose] def lkRhAbbrevSpec : Spec [] [i64] :=
  fun () m Q _ => Q (3#64, ()) m

@[expose] def lkRhMkRegularSpec : Spec [i64, i32] [i64] :=
  fun (rt, height, ()) m Q _ =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      ∀ p m',
        ((p = 0#64 ∧ MultiMayOom regs 16 ∧
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
         (∃ (regs' : List RegionEntry) (cap : Nat),
            SameRegionsGeom regs regs' ∧
            p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
            16 ≤ cap ∧ cap = allocCap 16 ∧ live p = none ∧
            (MultiHeapInv rt regs' (live.insert p cap) ⋆
             lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
             LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 2 0 4) ⋆
             cell (t := i32) (p + 8#64) height ⋆
             region (p + 12#64) (cap - 12) ⋆ R) m')) →
        Q (p, ()) m'

@[expose] def lkRhGetHeightSpec : Spec [i64] [i32] :=
  fun (h, ()) m Q _ =>
    if isTaggedScalar h = true then Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        if hdr.tag = 2#8 then
          ∃ (ht : BitVec 32),
            (LeanObjHdr.bytesRep.atPtr h hdr ⋆ cell (t := i32) (h + 8#64) ht ⋆ R) m ∧
            Q (ht, ()) m
        else
          (LeanObjHdr.bytesRep.atPtr h hdr ⋆ R) m ∧ Q (0#32, ()) m

@[expose] def lkRhIsTagSpec (t : BitVec 32) : Spec [i64] [i32] :=
  fun (h, ()) m Q _ =>
    lkObjTagSpec (h, ()) m
      (fun (tag, ()) m' => Q (if tag == t then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

/-- Read-only view of a `ReducibilityHints` object in memory `m` (allowing `h1 = h2`). -/
@[expose] def lkRhValAt (p : BitVec 64) (rh : LkReducibilityHints) (m : Mem 64) : Prop :=
  match rh with
  | .opaqueHint => p = 1#64
  | .abbrevHint => p = 3#64
  | .regularHint ht =>
    isTaggedScalar p = false ∧
    ∃ (hdr : LeanObjHdr) (F : Mem 64 → Prop),
      hdr.tag = 2#8 ∧ (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell (t := i32) (p + 8#64) ht ⋆ F) m

@[expose] def lkRhCompareSpec : Spec [i64, i64] [i32] :=
  fun (h1, h2, ()) m Q _ =>
    ∃ rh1 rh2 : LkReducibilityHints,
      lkRhValAt h1 rh1 m ∧ lkRhValAt h2 rh2 m ∧ Q (rh1.ordCode rh2, ()) m

@[expose] def lkRhLtSpec : Spec [i64, i64] [i32] :=
  fun (h1, h2, ()) m Q _ =>
    ∃ rh1 rh2 : LkReducibilityHints,
      lkRhValAt h1 rh1 m ∧ lkRhValAt h2 rh2 m ∧
      Q (if rh1.lt rh2 then 1#32 else 0#32, ()) m

/-- Uniform field-read spec for `lk_ctor_get(o, idx)`. -/
@[expose] def lkFieldGetSpec (idx : Nat) : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + BitVec.ofNat 64 (8 + idx * 8)) v ⋆ R) m ∧ Q (v, ()) m

/-- Uniform scalar-u8 read spec for `lk_ctor_get_uint8(o, off)`. -/
@[expose] def lkScalarU8GetSpec (off : Nat) : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ∃ (v : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + BitVec.ofNat 64 (8 + off)) v ⋆ R) m ∧ Q (v.setWidth 32, ()) m

@[expose] def lkCinfoKindSpec : Spec [i64] [i32] := lkObjTagSpec
@[expose] def lkCinfoValSpec : Spec [i64] [i64] := lkFieldGetSpec 0

@[expose] def lkCinfoToCValSpec : Spec [i64] [i64] :=
  fun (ci, ()) m Q _ =>
    ∃ (vp cv : BitVec 64) (R1 R2 : Mem 64 → Prop),
      (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cv ⋆ R2) m ∧ Q (cv, ()) m

@[expose] def lkCinfoCValFieldSpec (idx : Nat) : Spec [i64] [i64] :=
  fun (ci, ()) m Q _ =>
    ∃ (vp cv v : BitVec 64) (R1 R2 R3 : Mem 64 → Prop),
      (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cv ⋆ R2) m ∧
      (cell64 (cv + BitVec.ofNat 64 (8 + idx * 8)) v ⋆ R3) m ∧ Q (v, ()) m

@[expose] def lkCinfoHasValueSpec : Spec [i64, i32] [i32] :=
  fun (ci, allowOpaque, ()) m Q _ =>
    lkObjTagSpec (ci, ()) m
      (fun (k, ()) m' =>
        let r : BitVec 32 :=
          if k = 1#32 then 1#32
          else if k = 2#32 ∨ k = 3#32 then (if allowOpaque ≠ 0#32 then 1#32 else 0#32)
          else 0#32
        Q (r, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkCinfoValueOrNullSpec : Spec [i64, i32] [i64] :=
  fun (ci, allowOpaque, ()) m Q _ =>
    isTaggedScalar ci = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
      if hdr.tag = 1#8 ∨ (allowOpaque ≠ 0#32 ∧ (hdr.tag = 2#8 ∨ hdr.tag = 3#8)) then
        ∃ (vp val : BitVec 64) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 16#64) val ⋆ R2) m ∧ Q (val, ()) m
      else
        Q (0#64, ()) m

@[expose] def lkCinfoHintsSpec : Spec [i64] [i64] :=
  fun (ci, ()) m Q _ =>
    isTaggedScalar ci = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
      if hdr.tag = 1#8 then
        ∃ (vp hp : BitVec 64) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 24#64) hp ⋆ R2) m ∧ Q (hp, ()) m
      else
        Q (1#64, ()) m

@[expose] def lkCinfoIsPartialSpec : Spec [i64] [i32] :=
  fun (ci, ()) m Q _ =>
    isTaggedScalar ci = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
      if hdr.tag = 1#8 then
        ∃ (vp : BitVec 64) (s : BitVec 8) (R1 R2 : Mem 64 → Prop),
          (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell (t := i8) (vp + 40#64) s ⋆ R2) m ∧
          Q (if s = 2#8 then 1#32 else 0#32, ()) m
      else
        Q (0#32, ()) m

@[expose] def lkCinfoIsKindSpec (k : BitVec 32) : Spec [i64] [i32] :=
  lkRhIsTagSpec k

@[expose] def lkDeclQuotSpec : Spec [] [i64] :=
  fun () m Q _ => Q (9#64, ()) m

@[expose] def lkDeclIsUnsafeInductSpec : Spec [i64] [i32] :=
  fun (d, ()) m Q _ =>
    isTaggedScalar d = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr d hdr ⋆ R) m ∧
      if hdr.tag = 6#8 then
        ∃ (u : BitVec 8) (Ru : Mem 64 → Prop),
          (cell (t := i8) (d + 32#64) u ⋆ Ru) m ∧ Q (u.setWidth 32, ()) m
      else
        Q (0#32, ()) m

/-- Pure list-chain predicate in memory `m` (allowing persistent or heap `List` nodes). -/
@[expose] def lkListChainAt : Nat → BitVec 64 → Mem 64 → Prop
  | 0, xs, _ => isTaggedScalar xs = true
  | n + 1, xs, m =>
    isTaggedScalar xs = false ∧
    ∃ (tl : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (xs + 16#64) tl ⋆ R) m ∧ lkListChainAt n tl m

@[expose] def lkListLengthSpec : Spec [i64] [i64] :=
  fun (xs, ()) m Q _ =>
    ∃ n : Nat, lkListChainAt n xs m ∧ Q (BitVec.ofNat 64 n, ()) m

@[expose] def lkCinfoNumLParamsSpec : Spec [i64] [i64] :=
  fun (ci, ()) m Q _ =>
    ∃ (vp cv lp : BitVec 64) (n : Nat) (R1 R2 R3 : Mem 64 → Prop),
      (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cv ⋆ R2) m ∧
      (cell64 (cv + 16#64) lp ⋆ R3) m ∧ lkListChainAt n lp m ∧ Q (BitVec.ofNat 64 n, ()) m

@[expose] def lkEnvInitSpec : Spec [i64, i32] [] :=
  fun (env, trust, ()) m Q _ =>
    ∃ (v0 u0 g0 : BitVec 64) (R : Mem 64 → Prop),
      (region env 40 ⋆ cell64 (env + 40#64) v0 ⋆ cell64 (env + 48#64) u0 ⋆
        cell64 (env + 56#64) g0 ⋆ R) m ∧
      ∀ m', (lkEnvStructMem env 0#64 0#64 0#64 0#64 0x100#32 trust ⋆
        cell64 (env + 40#64) 0#64 ⋆ cell64 (env + 48#64) 0#64 ⋆
        cell64 (env + 56#64) 0#64 ⋆ R) m' → Q () m'

@[expose] def lkEnvLenSpec : Spec [i64] [i64] :=
  fun (env, ()) m Q _ =>
    ∃ (len : BitVec 64) (R : Mem 64 → Prop), (cell64 (env + 16#64) len ⋆ R) m ∧ Q (len, ()) m

@[expose] def lkEnvMarkQuotInitSpec : Spec [i64] [] :=
  fun (env, ()) m Q _ =>
    ∃ (old : BitVec 32) (ver : BitVec 64) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) old ⋆ cell64 (env + 40#64) ver ⋆ R) m ∧
      ∀ m', (cell (t := i32) (env + 32#64) (old ||| 1#32) ⋆
        cell64 (env + 40#64) (ver + 1#64) ⋆ R) m' →
        Q () m'

@[expose] def lkUpEnvIsQuotInitSpec : Spec [i64] [i32] :=
  fun (kenv, ()) m Q _ =>
    if kenv = 0#64 ∨ isTaggedScalar kenv = true then Q (0#32, ()) m
    else
      ∃ (b : BitVec 8) (R : Mem 64 → Prop),
        (cell (t := i8) (kenv + 72#64) b ⋆ R) m ∧
        Q (if b ≠ 0#8 then 1#32 else 0#32, ()) m

@[expose] def lkUpEnvTrustLevelSpec : Spec [i64] [i32] :=
  fun (kenv, ()) m Q _ =>
    if kenv = 0#64 ∨ isTaggedScalar kenv = true then Q (0#32, ()) m
    else
      ∃ (hdr : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 (kenv + 64#64) hdr ⋆ R1) m ∧
        if hdr = 0#64 ∨ isTaggedScalar hdr = true then Q (0#32, ()) m
        else
          ∃ (tl : BitVec 32) (R2 : Mem 64 → Prop),
            (cell (t := i32) (hdr + 72#64) tl ⋆ R2) m ∧ Q (tl, ()) m

@[expose] def evictUpstreamEntry (e : LkEnvEntryVal) : LkEnvEntryVal :=
  if (e.state &&& 0x0000000200000000#64) ≠ 0#64 then ⟨0#64, 0#64, 0#64, 2#64⟩ else e

@[expose] def evictUpstreamCounts (len tombs : BitVec 64) :
    List LkEnvEntryVal → BitVec 64 × BitVec 64
  | [] => (len, tombs)
  | e :: rest =>
    if (e.state &&& 0x0000000200000000#64) ≠ 0#64 then
      evictUpstreamCounts (if len ≠ 0#64 then len - 1#64 else len) (tombs + 1#64) rest
    else
      evictUpstreamCounts len tombs rest

@[expose] def lkEnvSetUpstreamSpec (env kenv gen : BitVec 64) (m : Mem 64)
    (Q : Tup Val [] → Mem 64 → Prop) : Prop :=
  ∃ (es cap len tombs : BitVec 64) (oldQi tl : BitVec 32)
    (ver oldUp oldGen : BitVec 64) (R : Mem 64 → Prop),
    if es = 0#64 then
      (lkEnvStructMem env es cap len tombs oldQi tl ⋆
        cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) oldUp ⋆
        cell64 (env + 56#64) oldGen ⋆ R) m ∧
      ∀ m',
        (lkEnvStructMem env es cap len tombs (oldQi &&& 1#32) tl ⋆
          cell64 (env + 40#64) (ver + 1#64) ⋆ cell64 (env + 48#64) kenv ⋆
          cell64 (env + 56#64) gen ⋆ R) m' →
        Q () m'
    else
      ∃ (slots : List LkEnvEntryVal),
        slots.length = cap.toNat ∧ cap.toNat * 32 < 2 ^ 64 ∧
        (lkEnvStructMem env es cap len tombs oldQi tl ⋆
          cell64 (env + 40#64) ver ⋆ cell64 (env + 48#64) oldUp ⋆
          cell64 (env + 56#64) oldGen ⋆ lkEnvEntriesMem es slots ⋆ R) m ∧
        let (len', tombs') := evictUpstreamCounts len tombs slots
        ∀ m',
          (lkEnvStructMem env es cap len' tombs' (oldQi &&& 1#32) tl ⋆
            cell64 (env + 40#64) (ver + 1#64) ⋆ cell64 (env + 48#64) kenv ⋆
            cell64 (env + 56#64) gen ⋆
            lkEnvEntriesMem es (slots.map evictUpstreamEntry) ⋆ R) m' →
          Q () m'

@[expose] def lkEnvAttachUpstreamSpec : Spec [i64, i64, i64] [] :=
  fun (env, kenv, gen, ()) m Q _ => lkEnvSetUpstreamSpec env kenv gen m Q

@[expose] def lkEnvDetachUpstreamSpec : Spec [i64] [] :=
  fun (env, ()) m Q _ => lkEnvSetUpstreamSpec env 0#64 0#64 m Q

@[expose] def lkEnvIsQuotInitSpec : Spec [i64] [i32] :=
  fun (env, ()) m Q _ =>
    ∃ (q : BitVec 32) (upEnv : BitVec 64) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 32#64) q ⋆ cell64 (env + 48#64) upEnv ⋆ R) m ∧
      if (q &&& 1#32) ≠ 0#32 then Q (1#32, ()) m
      else if upEnv = 0#64 then Q (0#32, ()) m
      else lkUpEnvIsQuotInitSpec (upEnv, ()) m Q (fun _ _ _ _ => False)

@[expose] def lkEnvTrustLevelSpec : Spec [i64] [i32] :=
  fun (env, ()) m Q _ =>
    ∃ (tl : BitVec 32) (upEnv : BitVec 64) (R : Mem 64 → Prop),
      (cell (t := i32) (env + 36#64) tl ⋆ cell64 (env + 48#64) upEnv ⋆ R) m ∧
      if upEnv = 0#64 then Q (tl, ()) m
      else lkUpEnvTrustLevelSpec (upEnv, ()) m Q (fun _ _ _ _ => False)

@[expose] def lkHashU64Spec : Spec [i64] [i64] :=
  fun (x, ()) m Q _ => Q (lkHashU64 x, ()) m

@[expose] def lkPsetInitSpec : Spec [i64] [] :=
  fun (s, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region s 24 ⋆ R) m ∧
      ∀ m', (lkPtrPairSetMem s 0#64 0#64 0#64 ⋆ R) m' → Q () m'

@[expose] def lkExprIsGroundSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (if lkDataIsGround d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkIsPropSortSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 ∨ isTaggedScalar e = true then Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧
        if hdr.tag = 3#8 then
          ∃ (u : BitVec 64) (Ru : Mem 64 → Prop),
            (cell64 (e + 8#64) u ⋆ Ru) m ∧ Q (if isTaggedScalar u then 1#32 else 0#32, ()) m
        else
          Q (0#32, ()) m

@[expose] def lkCinfoCanUnfoldSpec : Spec [i64, i64] [i32] :=
  fun (ci, us, ()) m Q _ =>
    if ci = 0#64 ∨ isTaggedScalar ci = true then Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr ci hdr ⋆ R) m ∧
        if hdr.tag = 1#8 then
          ∃ (vp cv lp : BitVec 64) (n1 n2 : Nat) (R1 R2 R3 : Mem 64 → Prop),
            (cell64 (ci + 8#64) vp ⋆ R1) m ∧ (cell64 (vp + 8#64) cv ⋆ R2) m ∧
            (cell64 (cv + 16#64) lp ⋆ R3) m ∧
            lkListChainAt n1 lp m ∧ lkListChainAt n2 us m ∧
            Q (if BitVec.ofNat 64 n1 == BitVec.ofNat 64 n2 then 1#32 else 0#32, ()) m
        else
          Q (0#32, ()) m

@[expose] def lkWhnfCacheInitSpec : Spec [i64] [] :=
  fun (c, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region c 24 ⋆ R) m ∧
      ∀ m', (lkWhnfCacheMem c 0#64 0#64 0#64 ⋆ R) m' → Q () m'

@[expose] def lkWhnfCacheLookupSpec : Spec [i64, i64] [i64] :=
  fun (c, key, ()) m Q _ =>
    if key = 0#64 ∨ isTaggedScalar key = true then Q (0#64, ()) m
    else
      ∃ (hdr : LeanObjHdr) (d : BitVec 64),
        lkExprObjDataAt key hdr d m ∧
        if lkDataIsGround d = false then Q (0#64, ()) m
        else
          ∃ (entriesPtr cap len : BitVec 64) (R : Mem 64 → Prop),
            if cap = 0#64 ∨ entriesPtr = 0#64 then
              (lkWhnfCacheMem c entriesPtr cap len ⋆ R) m ∧ Q (0#64, ()) m
            else
              ∃ (slots : List LkWhnfEntryVal),
                cap.toNat = slots.length ∧
                0 < slots.length ∧
                slots.length < 2 ^ 64 ∧
                (lkWhnfCacheMem c entriesPtr cap len ⋆
                 lkWhnfEntriesMem entriesPtr slots ⋆ R) m ∧
                Q (lkWhnfProbeLookup slots (cap - 1#64).toNat key
                    ((lkHashU64 key &&& (cap - 1#64)).toNat) slots.length, ()) m

@[expose] def lkWhnfCtxInitSpec : Spec [i64, i64, i64] [] :=
  fun (ctx, env, fuel, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region ctx 96 ⋆ R) m ∧
      ∀ m',
        (lkWhnfCtxMem ctx env 0#64 0#64 0#64 0#64 0#64 0#64 fuel 0#32 1#32 1#32
          0xFFFFFFFF#32 0#64 0#64 ⋆ R) m' →
        Q () m'

@[expose] def lkWhnfCtxSetFuelSpec : Spec [i64, i64] [] :=
  fun (ctx, fuel, ()) m Q _ =>
    ∃ (oldF : BitVec 64) (oldE : BitVec 32) (R : Mem 64 → Prop),
      (cell64 (ctx + 56#64) oldF ⋆ cell (t := i32) (ctx + 64#64) oldE ⋆ R) m ∧
      ∀ m', (cell64 (ctx + 56#64) fuel ⋆ cell (t := i32) (ctx + 64#64) 0#32 ⋆ R) m' → Q () m'

@[expose] def lkWhnfCtxLastErrSpec : Spec [i64] [i32] :=
  fun (ctx, ()) m Q _ =>
    ∃ (e : BitVec 32) (R : Mem 64 → Prop),
      (cell (t := i32) (ctx + 64#64) e ⋆ R) m ∧ Q (e, ()) m

end

end LeanQbe.T.Examples.LeanKernel.Env.Spec
