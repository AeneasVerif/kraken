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
public import LeanQbe.T.Std.BigNum.Spec
public import LeanQbe.T.Std.BigNum.LeanNat.Spec
public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Level
public import LeanQbe.T.Examples.LeanKernel.Core.Expr
public import LeanQbe.T.Examples.LeanKernel.Core.ExprEq
public import LeanQbe.T.Examples.LeanKernel.Core.Replace
public import LeanQbe.T.Examples.LeanKernel.Core.Instantiate
public import LeanQbe.T.Examples.LeanKernel.Core.Abstract

/-!
# Formal Specifications, Pure Models, & Two-Zone Realizations (`Examples/LeanKernel/Core/Spec`)

Exact mathematical specification layer for `LK-2b` (`Name`, `Level`, 12-kind `Expr`, `Expr.Data`,
`expr_eq_fn`, 16-slot `replace_cache`, `Instantiate`, and `Abstract`):
1. **Pure Upstream Hashing & Bit-Packing**:
   - Exact `lkMixHash`, `lkMixHash32`, `lkHashStrBytes`, `lkLevelMkData`, `lkExprMkData`, and
     `lkExprMkAppData` matching Lean `4.37.0-nightly-2026-11-08` bit-for-bit.
2. **Pure Inductive Models & Structural Predicates**:
   - `LkName`, `LkLevel`, `LkLiteral`, `LkBinderInfo`, `LkDataValue`, `LkExpr` (all 12 ctors).
   - Both the cached 64-bit `Level.data` / `Expr.data` AND independent pure structural predicates
     (`structLooseBVarRange`, `structHasFVar`, `structHasExprMVar`, `structHasLevelMVar`,
     `structHasLevelParam`, `structApproxDepth`, `LkLevel.structHasMVar`/`structHasParam`/
     `structDepth`).
   - Pure structural operations (`LkName.cmp`/`quickCmp`, `LkLevel.mkMax`/`mkIMax`/`geqCore`/
     `substParams`/`eval`, `LkExpr.eqWith`, `liftLooseBVarsPure`, `lowerLooseBVarsPure`,
     `instantiatePure`, `abstractPure`, `instantiateLParamsPure`).
3. **Two-Zone Separation-Logic Realizations (`LkTwoZoneInv = H_heap ∪ H_persist`)**:
   - Uniform realization predicates `LkName.Realizes`, `LkLevel.Realizes`, `LkExpr.Realizes`
     covering both mutable `C0MultiHeap` objects (`H_heap`) and read-only `.olean` objects
     (`H_persist`), plus `ReplaceCacheInv` and `PtrPairSetEqInv`.
4. **Exit-Insensitive (`Spec.XFree`) WP Contracts** for the certified `LK-2b` core functions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.Core.Spec

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.LeanNat
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.HashMap
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract

public section

/-! ## 0. Re-exported Unified `Runtime.Spec` Two-Zone Model & Runtime WP Contracts -/

export LeanQbe.T.Examples.LeanKernel.Runtime.Spec (
  lkMaxCtorTag lkTagPromise lkTagClosure lkTagArray lkTagSArray lkTagString lkTagMpz
  lkTagThunk lkTagTask lkTagRef lkTagExternal lkMaxCtorNumObjs lkMaxCtorScalarsSize
  lkMaxSmallNat lkRcStuckSt lkRcSticky lkRcStickyDrop lkRcLastMt lkRcIsLastRef
  lkBox lkUnbox lkAlign8 lkCtorRawSize lkCtorAlignedSize lkMkCtorHdr lkIncRcN lkDecRc1
  LkRtMeta lkRtMetaMem LkObjPayload LkHeapObj LkPersistObj LkHeapMap LkPersistMap
  lkHeapObjsMem lkPersistObjsMem LkPersistMem LkHeapZoneInv LkTwoZoneInv LkNatDenotes
  LkHasDelCap lkDelStackMem LkZoneCoreInv lkExtraLiveOfObj lkDecChildStep lkDecChildrenSteps
  LkWorklistDropN LkWorklistDrop LkDecChildOomPost LkDecChildrenOomPost LkWorklistDropOomSafe
  lkRtInitSpec lkBoxSpec lkUnboxSpec lkIsScalarSpec lkObjTagSpec lkIsExclusiveSpec
  lkIncNSpec lkIncSpec lkAllocCtorSpec lkAllocCtorRegionSpec lkCtorGetSpec lkCtorSetSpec
  lkCtorGetU8Spec lkCtorSetU8Spec lkCtorGetU64Spec lkCtorSetU64Spec lkDecNonFreeSpec
  lkDelPushSpec lkDecChildSpec lkDecChildUncondSpec lkDecChildFullSpec
  lkDropChildrenSpec lkDropChildrenUncondSpec lkDropChildrenFullSpec
  lkDecSpec lkDecUncondSpec lkDecFullSpec lkDecCoreSpec lkStringSizeSpec lkStringByteAtSpec
)

/-- Read-only view of an `Expr`/`Level` heap or persistent node's header and cached 64-bit `Data`
word inside memory `m` without separating it from the rest of the heap (allowing shared
subexpressions such as `App(x, x)` or `Lam(_, x, x)`). -/
@[expose] def lkExprObjDataAt (p : BitVec 64) (hdr : LeanObjHdr) (d : BitVec 64)
    (m : Mem 64) : Prop :=
  ∃ F : Mem 64 → Prop,
    (LeanObjHdr.bytesRep.atPtr p hdr ⋆
     cell64 (p + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ F) m

/-- Read-only view of a `Name`'s cached 64-bit hash inside memory `m` (without separating it). -/
@[expose] def lkNameHashAt (n : BitVec 64) (h : BitVec 64) (m : Mem 64) : Prop :=
  if isTaggedScalar n = true then h = 1723#64
  else ∃ F : Mem 64 → Prop, (cell64 (n + 24#64) h ⋆ F) m

/-- Read-only view of a `Level`'s 64-bit `Level.Data` word inside memory `m` (without separating
it). -/
@[expose] def lkLevelDataAt (u : BitVec 64) (d : BitVec 64) (m : Mem 64) : Prop :=
  if isTaggedScalar u = true then d = 2221#64
  else ∃ hdr : LeanObjHdr, lkExprObjDataAt u hdr d m

/-! ## 1. Exact Upstream Lean `4.37.0` Hashing & Bit-Packing -/

@[expose] def lkMixHash (h k : BitVec 64) : BitVec 64 :=
  let m : BitVec 64 := 0xc6a4a7935bd1e995#64
  let k1 := k * m
  let k2 := k1 ^^^ (k1 >>> 47)
  let k3 := k2 ^^^ m
  (h ^^^ k3) * m

@[expose] def lkMixHash32 (h k : BitVec 32) : BitVec 32 :=
  let k1 := k * 0xcc9e2d51#32
  let k2 := k1 ^^^ (k1 >>> 15)
  let k3 := k2 * 0x1b873593#32
  let h1 := h ^^^ k3
  let h2 := (h1 <<< 13) ||| (h1 >>> 19)
  h2 * 5#32 + 0xe6546b64#32

@[expose] def lkHashStrBlock (bs : List UInt8) (off : Nat) : BitVec 64 :=
  let b (i : Nat) : BitVec 64 := (bs.getD (off + i) 0).toBitVec.setWidth 64
  b 0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

@[expose] def lkHashStrBlocks (bs : List UInt8) (i nblocks : Nat) (h : BitVec 64) : BitVec 64 :=
  Nat.rec (motive := fun _ => Nat → BitVec 64 → BitVec 64)
    (fun _ h => h)
    (fun _ ih i h =>
      let m : BitVec 64 := 0xc6a4a7935bd1e995#64
      let k0 := lkHashStrBlock bs (i * 8)
      let k1 := k0 * m
      let k2 := k1 ^^^ (k1 >>> 47)
      let k3 := k2 * m
      let h' := (h ^^^ k3) * m
      ih (i + 1) h')
    nblocks i h

@[expose] def lkHashStrTail (bs : List UInt8) (tailOff : Nat) : Nat → BitVec 64 → BitVec 64
  | 0, h => h
  | j + 1, h =>
    let b : BitVec 64 := (bs.getD (tailOff + j) 0).toBitVec.setWidth 64
    lkHashStrTail bs tailOff j (h ^^^ (b <<< (j * 8)))

@[expose] def lkHashStrBytes (bs : List UInt8) (seed : BitVec 64 := 11#64) : BitVec 64 :=
  let m : BitVec 64 := 0xc6a4a7935bd1e995#64
  let len := bs.length
  let h0 := seed ^^^ (BitVec.ofNat 64 len * m)
  let nblocks := len / 8
  let h1 := lkHashStrBlocks bs 0 nblocks h0
  let rem := len % 8
  let h2 := if rem = 0 then h1 else (lkHashStrTail bs (nblocks * 8) rem h1) * m
  let h3 := (h2 ^^^ (h2 >>> 47)) * m
  h3 ^^^ (h3 >>> 47)

/-- Folds remaining 64-bit limbs into `h` via `lkMixHash` (`mpz.cpp:22-34`). -/
@[expose] def lkHashLimbsAcc (h : BitVec 64) : List (BitVec 64) → BitVec 64
  | [] => h
  | w :: ws => lkHashLimbsAcc (lkMixHash h w) ws

/-- Strips trailing zero 64-bit limbs (`mpz.cpp:25`). -/
@[expose] def lkTrimZeroLimbs : List (BitVec 64) → List (BitVec 64)
  | [] => []
  | w :: ws =>
    match lkTrimZeroLimbs ws with
    | [] => if w = 0#64 then [] else [w]
    | ws' => w :: ws'

/-- Multi-limb `mpz::hash64()` (`mpz.cpp:22-34, 254-257`). -/
@[expose] def lkHashLimbs (limbs : List (BitVec 64)) : BitVec 64 :=
  match lkTrimZeroLimbs limbs with
  | [] => 0#64
  | w :: ws => lkHashLimbsAcc w ws

/-- Little-endian 64-bit limbs of `n : Nat` (no trailing zeros). -/
@[expose] def lkNatLimbs (n : Nat) : List (BitVec 64) :=
  if h : n = 0 then []
  else BitVec.ofNat 64 n :: lkNatLimbs (n / 2 ^ 64)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Upstream `lean_nat_hash` / `Literal.natHash` (`lean.h:1893-1895`, `mpz.cpp:22-34`). -/
@[expose] def lkNatHash (n : Nat) : BitVec 64 :=
  lkHashLimbs (lkNatLimbs n)

@[expose] def lkNameNumHashPart (n : Nat) : BitVec 64 :=
  if n < 2 ^ 64 then BitVec.ofNat 64 n else 17#64

@[expose] def lkLevelMaxDepth : Nat := 0xFFFFFF
@[expose] def lkExprMaxBvr : Nat := 0xFFFFF
@[expose] def lkExprMaxDepth : Nat := 255

@[expose] def lkLevelMkData (h : BitVec 64) (depth : Nat) (hasMVar hasParam : Bool) : BitVec 64 :=
  let h32 : BitVec 64 := h &&& 0xFFFFFFFF#64
  let hm : BitVec 64 := if hasMVar then (1#64 <<< 32) else 0#64
  let hp : BitVec 64 := if hasParam then (1#64 <<< 33) else 0#64
  let d : Nat := if depth > lkLevelMaxDepth then lkLevelMaxDepth else depth
  let dp : BitVec 64 := BitVec.ofNat 64 d <<< 40
  h32 ||| hm ||| hp ||| dp

@[expose] def lkExprFlagsWord (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : BitVec 32 :=
  (if hasFVar then 1#32 else 0#32) |||
  (if hasExprMVar then 2#32 else 0#32) |||
  (if hasLevelMVar then 4#32 else 0#32) |||
  (if hasLevelParam then 8#32 else 0#32)

@[expose] def lkExprMkDataFlags (h : BitVec 32) (bvr : Nat) (approxDepth : Nat)
    (flags : BitVec 32) : BitVec 64 :=
  let d : Nat := if approxDepth > lkExprMaxDepth then lkExprMaxDepth else approxDepth
  let b : Nat := if bvr > lkExprMaxBvr then lkExprMaxBvr else bvr
  let w0 : BitVec 64 := h.setWidth 64
  let w1 : BitVec 64 := (BitVec.ofNat 64 d) <<< 32
  let w2 : BitVec 64 := ((flags &&& 15#32).setWidth 64) <<< 40
  let w3 : BitVec 64 := (BitVec.ofNat 64 b) <<< 44
  w0 ||| w1 ||| w2 ||| w3

@[expose] def lkExprMkData (h : BitVec 32) (bvr : Nat) (approxDepth : Nat)
    (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : BitVec 64 :=
  lkExprMkDataFlags h bvr approxDepth
    (lkExprFlagsWord hasFVar hasExprMVar hasLevelMVar hasLevelParam)

@[expose] def lkExprMkAppData (fData aData : BitVec 64) : BitVec 64 :=
  let fd := (fData >>> 32) &&& 255#64
  let ad := (aData >>> 32) &&& 255#64
  let md := if fd.toNat > ad.toNat then fd else ad
  let d := if md.toNat < 254 then md + 1#64 else 255#64
  let fb := fData >>> 44
  let ab := aData >>> 44
  let bvr := if fb.toNat > ab.toNat then fb else ab
  let h := lkMixHash32 (fData.setWidth 32) (aData.setWidth 32)
  let fl := (fData ||| aData) &&& 0x00000F0000000000#64
  h.setWidth 64 ||| (d <<< 32) ||| fl ||| (bvr <<< 44)

@[expose] def lkDataHash (d : BitVec 64) : BitVec 32 := d.setWidth 32
@[expose] def lkDataApproxDepth (d : BitVec 64) : Nat := ((d >>> 32) &&& 255#64).toNat
@[expose] def lkDataHasFVar (d : BitVec 64) : Bool := ((d >>> 40) &&& 1#64) == 1#64
@[expose] def lkDataHasExprMVar (d : BitVec 64) : Bool := ((d >>> 41) &&& 1#64) == 1#64
@[expose] def lkDataHasLevelMVar (d : BitVec 64) : Bool := ((d >>> 42) &&& 1#64) == 1#64
@[expose] def lkDataHasLevelParam (d : BitVec 64) : Bool := ((d >>> 43) &&& 1#64) == 1#64
@[expose] def lkDataLooseBVarRange (d : BitVec 64) : Nat := (d >>> 44).toNat

@[expose] def lkLvlDataHash (d : BitVec 64) : BitVec 64 := d &&& 0xFFFFFFFF#64
@[expose] def lkLvlDataHasMVar (d : BitVec 64) : Bool := ((d >>> 32) &&& 1#64) == 1#64
@[expose] def lkLvlDataHasParam (d : BitVec 64) : Bool := ((d >>> 33) &&& 1#64) == 1#64
@[expose] def lkLvlDataDepth (d : BitVec 64) : Nat := (d >>> 40).toNat

/-! ## 2. Pure Inductive Models: `LkName`, `LkLevel`, `LkLiteral`, `LkExpr` -/

inductive LkName where
  | anonymous
  | str (pre : LkName) (s : List UInt8)
  | num (pre : LkName) (n : Nat)
  deriving DecidableEq, Repr

@[expose] def LkName.hash : LkName → BitVec 64
  | .anonymous => 1723#64
  | .str p s => lkMixHash p.hash (lkHashStrBytes s 11#64)
  | .num p n => lkMixHash p.hash (lkNameNumHashPart n)

@[expose] def lkBytesCmp : List UInt8 → List UInt8 → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a < b then .lt else if b < a then .gt else lkBytesCmp as bs

@[expose] def LkName.cmp : LkName → LkName → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .num p1 n1, .num p2 n2 =>
    match p1.cmp p2 with
    | .eq => compare n1 n2
    | ord => ord
  | .num _ _, .str _ _ => .lt
  | .str _ _, .num _ _ => .gt
  | .str p1 s1, .str p2 s2 =>
    match p1.cmp p2 with
    | .eq => lkBytesCmp s1 s2
    | ord => ord

@[expose] def LkName.quickCmpAux : LkName → LkName → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .num p1 n1, .num p2 n2 =>
    match compare n1 n2 with
    | .eq => p1.quickCmpAux p2
    | ord => ord
  | .num _ _, .str _ _ => .lt
  | .str _ _, .num _ _ => .gt
  | .str p1 s1, .str p2 s2 =>
    match lkBytesCmp s1 s2 with
    | .eq => p1.quickCmpAux p2
    | ord => ord

@[expose] def LkName.quickCmp (a b : LkName) : Ordering :=
  match compare a.hash.toNat b.hash.toNat with
  | .eq => a.quickCmpAux b
  | ord => ord

@[expose] def LkName.quickLt (a b : LkName) : Bool :=
  a.quickCmp b == .lt

/-- Root component of a hierarchical `LkName` (`util/name.cpp:157-163`). -/
@[expose] def LkName.getRoot : LkName → LkName
  | .anonymous => .anonymous
  | .str .anonymous s => .str .anonymous s
  | .num .anonymous n => .num .anonymous n
  | .str pre _ => pre.getRoot
  | .num pre _ => pre.getRoot

/-- Prefix predicate matching upstream `Lean.Name.isPrefixOf` (`Lean/Data/Name.lean:55-58`). -/
@[expose] def LkName.isPrefixOf (p : LkName) : LkName → Bool
  | .anonymous => p == .anonymous
  | n@(.str pre _) => p == n || p.isPrefixOf pre
  | n@(.num pre _) => p == n || p.isPrefixOf pre

/-- Unhygienic concatenation matching `Lean.Name.appendCore` / C++ `operator+`. -/
@[expose] def LkName.appendCore (a : LkName) : LkName → LkName
  | .anonymous => a
  | .str pre s => .str (a.appendCore pre) s
  | .num pre n => .num (a.appendCore pre) n

/-- ASCII bytes of `"_hyg"` (`[95, 104, 121, 103]`). -/
@[expose] def lkHygBytes : List UInt8 := [95, 104, 121, 103]

/-- ASCII bytes of `"_@"` (`[95, 64]`). -/
@[expose] def lkMacroAtBytes : List UInt8 := [95, 64]

/-- Exact upstream `Lean.Name.hasMacroScopes` (`Init/Prelude.lean:5809-5812`). -/
@[expose] def LkName.hasMacroScopes : LkName → Bool
  | .str _ s => s == lkHygBytes
  | .num p _ => p.hasMacroScopes
  | .anonymous => false

/-- Auxiliary strip for `LkName.eraseMacroScopes` (`Init/Prelude.lean:5814-5819`). -/
@[expose] def LkName.eraseMacroScopesAux : LkName → LkName
  | .str p s => if s == lkMacroAtBytes then p else p.eraseMacroScopesAux
  | .num p _ => p.eraseMacroScopesAux
  | .anonymous => .anonymous

/-- Exact upstream `Lean.Name.eraseMacroScopes` (`Init/Prelude.lean:5822-5825`). -/
@[expose] def LkName.eraseMacroScopes (n : LkName) : LkName :=
  if n.hasMacroScopes then n.eraseMacroScopesAux else n

/-- Pure model of upstream `Lean.MacroScopesView` (`Init/Prelude.lean:5845-5855`). -/
structure LkMacroScopesView where
  name     : LkName
  imported : LkName
  ctx      : LkName
  scopes   : List Nat
  deriving DecidableEq, Repr

@[expose] def LkMacroScopesView.default : LkMacroScopesView :=
  { name := .anonymous, imported := .anonymous, ctx := .anonymous, scopes := [] }

/-- Exact upstream `Lean.MacroScopesView.review` (`Init/Prelude.lean:5860-5865`). -/
@[expose] def LkMacroScopesView.review (view : LkMacroScopesView) : LkName :=
  match view.scopes with
  | [] => view.name
  | _ :: _ =>
    let base := LkName.str
      (((LkName.str view.name lkMacroAtBytes).appendCore view.imported).appendCore view.ctx)
      lkHygBytes
    view.scopes.foldl LkName.num base

/-- Exact upstream `assembleParts` (`Init/Prelude.lean:5867-5871`). -/
@[expose] def lkAssembleParts : List LkName → LkName → LkName
  | [], acc => acc
  | .str _ s :: ps, acc => lkAssembleParts ps (.str acc s)
  | .num _ n :: ps, acc => lkAssembleParts ps (.num acc n)
  | .anonymous :: _, _ => .anonymous

/-- Exact upstream `extractImported` (`Init/Prelude.lean:5873-5879`). -/
@[expose] def lkExtractImported (scps : List Nat) (mainModule : LkName) :
    LkName → List LkName → LkMacroScopesView
  | n@(.str p str), parts =>
    if str == lkMacroAtBytes then
      { name := p, ctx := mainModule, imported := lkAssembleParts parts .anonymous, scopes := scps }
    else
      lkExtractImported scps mainModule p (n :: parts)
  | n@(.num p _), parts => lkExtractImported scps mainModule p (n :: parts)
  | .anonymous, _ => LkMacroScopesView.default

/-- Exact upstream `extractMainModule` (`Init/Prelude.lean:5881-5887`). -/
@[expose] def lkExtractMainModule (scps : List Nat) :
    LkName → List LkName → LkMacroScopesView
  | n@(.str p str), parts =>
    if str == lkMacroAtBytes then
      { name := p, ctx := lkAssembleParts parts .anonymous, imported := .anonymous, scopes := scps }
    else
      lkExtractMainModule scps p (n :: parts)
  | n@(.num _ _), acc =>
    lkExtractImported scps (lkAssembleParts acc .anonymous) n []
  | .anonymous, _ => LkMacroScopesView.default

/-- Exact upstream `extractMacroScopesAux` (`Init/Prelude.lean:5889-5892`). -/
@[expose] def lkExtractMacroScopesAux : LkName → List Nat → LkMacroScopesView
  | .num p scp, acc => lkExtractMacroScopesAux p (scp :: acc)
  | .str p _, acc => lkExtractMainModule acc p []
  | .anonymous, _ => LkMacroScopesView.default

/-- Exact upstream `Lean.extractMacroScopes` (`Init/Prelude.lean:5898-5901`). -/
@[expose] def LkName.extractMacroScopes (n : LkName) : LkMacroScopesView :=
  if n.hasMacroScopes then lkExtractMacroScopesAux n []
  else { name := n, scopes := [], imported := .anonymous, ctx := .anonymous }

/-- Exact upstream `Lean.Name.modifyBase` (`Init/Meta/Defs.lean:309-314`). -/
@[expose] def LkName.modifyBase (n : LkName) (f : LkName → LkName) : LkName :=
  if n.hasMacroScopes then
    let view := n.extractMacroScopes
    { view with name := f view.name }.review
  else
    f n

/-- Exact upstream macro-scope-aware `Lean.Name.append` (`Init/Prelude.lean:5928-5938`). -/
@[expose] def LkName.append (a b : LkName) : LkName :=
  match a.hasMacroScopes, b.hasMacroScopes with
  | true, true => .anonymous
  | true, false =>
    let view := a.extractMacroScopes
    { view with name := view.name.appendCore b }.review
  | false, true =>
    let view := b.extractMacroScopes
    { view with name := a.appendCore view.name }.review
  | false, false => a.appendCore b

/-- Unhygienic leaf-string suffix append (core operation inside `LkName.appendAfter`). -/
@[expose] def LkName.appendAfterCore (n : LkName) (suf : List UInt8) : LkName :=
  match n with
  | .str pre s => .str pre (s ++ suf)
  | _ => .str n suf

/-- Exact upstream macro-scope-aware `Lean.Name.appendAfter` (`Init/Meta/Defs.lean:316-320`). -/
@[expose] def LkName.appendAfter (n : LkName) (suf : List UInt8) : LkName :=
  n.modifyBase (fun base => base.appendAfterCore suf)

/-- Rightmost `.str pre "_@"` ancestor node of `n`, or `none` if absent. -/
@[expose] def lkNameFindMacroAt : LkName → Option LkName
  | .anonymous => none
  | n@(.str pre s) => if s == lkMacroAtBytes then some n else lkNameFindMacroAt pre
  | .num pre _ => lkNameFindMacroAt pre

/-- Suffix of `n` from its rightmost `.str _ "_@"` component inclusive through the leaf
(or all of `n` if no `_@` component exists), matching `lk_name_reattach_macro_scopes`. -/
@[expose] def lkNameMacroSuffix : LkName → LkName
  | .anonymous => .anonymous
  | .str pre s =>
    if s == lkMacroAtBytes then .str .anonymous s else .str (lkNameMacroSuffix pre) s
  | .num pre k => .num (lkNameMacroSuffix pre) k

/-- Exact upstream `Lean.Name.replacePrefix` / C++ `name::replace_prefix`
(`Init/Meta/Defs.lean:293-297`, `src/util/name.cpp:199-211`). -/
@[expose] def LkName.replacePrefix (n queryP newP : LkName) : LkName :=
  if n == queryP then newP
  else match n with
  | .anonymous => .anonymous
  | .str p s => .str (p.replacePrefix queryP newP) s
  | .num p k => .num (p.replacePrefix queryP newP) k

inductive LkLevel where
  | zero
  | succ (u : LkLevel)
  | max (u v : LkLevel)
  | imax (u v : LkLevel)
  | param (n : LkName)
  | mvar (n : LkName)
  deriving DecidableEq, Repr

@[expose] def LkLevel.structHasMVar : LkLevel → Bool
  | .zero => false
  | .succ u => u.structHasMVar
  | .max u v => u.structHasMVar || v.structHasMVar
  | .imax u v => u.structHasMVar || v.structHasMVar
  | .param _ => false
  | .mvar _ => true

@[expose] def LkLevel.structHasParam : LkLevel → Bool
  | .zero => false
  | .succ u => u.structHasParam
  | .max u v => u.structHasParam || v.structHasParam
  | .imax u v => u.structHasParam || v.structHasParam
  | .param _ => true
  | .mvar _ => false

@[expose] def LkLevel.structDepth : LkLevel → Nat
  | .zero => 0
  | .succ u => u.structDepth + 1
  | .max u v => Nat.max u.structDepth v.structDepth + 1
  | .imax u v => Nat.max u.structDepth v.structDepth + 1
  | .param _ => 0
  | .mvar _ => 0

@[expose] def LkLevel.DepthBounded (u : LkLevel) : Prop :=
  u.structDepth ≤ lkLevelMaxDepth

/-- Cached 64-bit `Level.Data` computed bottom-up from children (exact match to `lk_level_mk_*`). -/
@[expose] def LkLevel.data : LkLevel → BitVec 64
  | .zero => lkLevelMkData 2221#64 0 false false
  | .mvar n => lkLevelMkData (lkMixHash 2237#64 (lkMixHash 0#64 n.hash)) 0 true false
  | .param n => lkLevelMkData (lkMixHash 2239#64 n.hash) 0 false true
  | .succ u =>
    let ud := u.data
    lkLevelMkData (lkMixHash 2243#64 (lkLvlDataHash ud))
      (lkLvlDataDepth ud + 1) (lkLvlDataHasMVar ud) (lkLvlDataHasParam ud)
  | .max u v =>
    let ud := u.data
    let vd := v.data
    lkLevelMkData (lkMixHash 2251#64 (lkMixHash (lkLvlDataHash ud) (lkLvlDataHash vd)))
      (Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1)
      (lkLvlDataHasMVar ud || lkLvlDataHasMVar vd)
      (lkLvlDataHasParam ud || lkLvlDataHasParam vd)
  | .imax u v =>
    let ud := u.data
    let vd := v.data
    lkLevelMkData (lkMixHash 2267#64 (lkMixHash (lkLvlDataHash ud) (lkLvlDataHash vd)))
      (Nat.max (lkLvlDataDepth ud) (lkLvlDataDepth vd) + 1)
      (lkLvlDataHasMVar ud || lkLvlDataHasMVar vd)
      (lkLvlDataHasParam ud || lkLvlDataHasParam vd)

@[expose] def lkNatIMax (a b : Nat) : Nat :=
  if b = 0 then 0 else Nat.max a b

@[expose] def LkLevel.eval (ρ : LkName → Nat) : LkLevel → Nat
  | .zero => 0
  | .succ u => u.eval ρ + 1
  | .max u v => Nat.max (u.eval ρ) (v.eval ρ)
  | .imax u v => lkNatIMax (u.eval ρ) (v.eval ρ)
  | .param n => ρ n
  | .mvar n => ρ n

@[expose] def LkLevel.isNeverZero : LkLevel → Bool
  | .zero => false
  | .param _ => false
  | .mvar _ => false
  | .succ _ => true
  | .max u v => u.isNeverZero || v.isNeverZero
  | .imax _ v => v.isNeverZero

@[expose] def LkLevel.isAlwaysZero : LkLevel → Bool
  | .zero => true
  | .param _ => false
  | .mvar _ => false
  | .succ _ => false
  | .max u v => u.isAlwaysZero && v.isAlwaysZero
  | .imax _ v => v.isAlwaysZero

@[expose] def LkLevel.getOffset : LkLevel → Nat
  | .succ u => u.getOffset + 1
  | _ => 0

@[expose] def LkLevel.getLevelOffset : LkLevel → LkLevel
  | .succ u => u.getLevelOffset
  | u => u

@[expose] def LkLevel.isExplicit : LkLevel → Bool
  | .zero => true
  | .succ u => !u.structHasMVar && !u.structHasParam && u.isExplicit
  | _ => false

@[expose] def LkLevel.subsumes (u v : LkLevel) : Bool :=
  if v.isExplicit && u.getOffset ≥ v.getOffset then true
  else match u with
    | .max u1 u2 => v == u1 || v == u2
    | _ => false

@[expose] def LkLevel.mkMax (u v : LkLevel) : LkLevel :=
  if u == v then u
  else if u == .zero then v
  else if v == .zero then u
  else if u.subsumes v then u
  else if v.subsumes u then v
  else if u.getLevelOffset == v.getLevelOffset then
    if u.getOffset ≥ v.getOffset then u else v
  else .max u v

@[expose] def LkLevel.mkIMax (u v : LkLevel) : LkLevel :=
  if v.isNeverZero then LkLevel.mkMax u v
  else if v == .zero then .zero
  else if u == .zero || u == .succ .zero then v
  else if u == v then u
  else .imax u v

/-- A level whose every `max`/`imax` node is already in `mkMax`/`mkIMax` normal form (upheld by
all levels built via smart constructors; needed for pointer-sharing `update_max` in
`lk_level_instantiate`, `level.cpp:270-277`). -/
@[expose] def LkLevel.IsReduced : LkLevel → Prop
  | .zero | .param _ | .mvar _ => True
  | .succ v => v.IsReduced
  | .max v1 v2 => v1.IsReduced ∧ v2.IsReduced ∧ LkLevel.mkMax v1 v2 = .max v1 v2
  | .imax v1 v2 => v1.IsReduced ∧ v2.IsReduced ∧ LkLevel.mkIMax v1 v2 = .imax v1 v2

/-- Add `k` nested `.succ` constructors onto `u`. -/
@[expose] def LkLevel.addOffset : LkLevel → Nat → LkLevel
  | u, 0 => u
  | u, k + 1 => (LkLevel.addOffset u k).succ

/-- Structural lexicographical order on `LkName` matching `LkName.cmp` / `Lean.Name.lt`
(`.anonymous < .num < .str`, root-to-leaf lexicographic). -/
@[expose] def lkNameLexLt (a b : LkName) : Bool :=
  a.cmp b == .lt

/-- Constructor rank matching `Lean.Level.ctorToNat` (`Lean/Level.lean:266-272`) and
`Core/Level.lean:lk_level_ctor_rank` (`zero < param < mvar < succ < max < imax`). -/
@[expose] def lkLevelCtorRank : LkLevel → Nat
  | .zero => 0
  | .param _ => 1
  | .mvar _ => 2
  | .succ _ => 3
  | .max _ _ => 4
  | .imax _ _ => 5

private theorem lkLevel_getLevelOffset_sizeOf_le (t : LkLevel) :
    sizeOf t.getLevelOffset ≤ sizeOf t := by
  induction t with
  | succ x ih => simp [LkLevel.getLevelOffset]; omega
  | _ => simp [LkLevel.getLevelOffset]

/-- Total order on universe levels matching upstream `Lean.Level.normLtAux`
(`Lean/Level.lean:274-301`) and `Core/Level.lean:lk_level_norm_lt`: strips `.succ` offsets
recursively on subterms, uses pure lexicographical `lkNameLexLt` on `.param`/`.mvar` (never hash
order), and ranks `zero < param < mvar < max < imax`. -/
@[expose] def lkLevelNormLtCore (u v : LkLevel) : Bool :=
  let bu := u.getLevelOffset
  let bv := v.getLevelOffset
  if bu == bv then u.getOffset < v.getOffset
  else match _hu : bu, _hv : bv with
  | .param a, .param b => lkNameLexLt a b
  | .mvar a, .mvar b => lkNameLexLt a b
  | .max a1 a2, .max b1 b2 =>
    if a1 == b1 then lkLevelNormLtCore a2 b2 else lkLevelNormLtCore a1 b1
  | .imax a1 a2, .imax b1 b2 =>
    if a1 == b1 then lkLevelNormLtCore a2 b2 else lkLevelNormLtCore a1 b1
  | _, _ => lkLevelCtorRank bu < lkLevelCtorRank bv
termination_by sizeOf u + sizeOf v
decreasing_by
  all_goals
    have hlu := lkLevel_getLevelOffset_sizeOf_le u
    have hlv := lkLevel_getLevelOffset_sizeOf_le v
    dsimp only [bu, bv] at _hu _hv
    rw [_hu] at hlu
    rw [_hv] at hlv
    simp only [LkLevel.max.sizeOf_spec, LkLevel.imax.sizeOf_spec] at hlu hlv
    omega

@[expose] def lkLevelNormLt (u v : LkLevel) : Bool :=
  lkLevelNormLtCore u v

@[expose] def lkInsertSorted (x : LkLevel) : List LkLevel → List LkLevel
  | [] => [x]
  | y :: ys => if lkLevelNormLt x y then x :: y :: ys else y :: lkInsertSorted x ys

@[expose] def lkSortLevels : List LkLevel → List LkLevel
  | [] => []
  | x :: xs => lkInsertSorted x (lkSortLevels xs)

@[expose] def lkDedupMaxArgs : List LkLevel → List LkLevel
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x.getLevelOffset == y.getLevelOffset then
      lkDedupMaxArgs (y :: rest)
    else
      x :: lkDedupMaxArgs (y :: rest)

@[expose] def lkDropSubsumedExplicit (xs : List LkLevel) : List LkLevel :=
  match xs with
  | x :: rest =>
    if x.getLevelOffset == .zero && rest.any (fun y => y.getOffset ≥ x.getOffset) then rest
    else x :: rest
  | [] => []

/-- Left-associative n-ary `max` matching `Lean.Level.mkMaxAux` (`Lean/Level.lean:323-346`)
and `Core/Level.lean:lk_level_finish_max` (`Core/Level.lean:828-849`). -/
@[expose] def lkMkNaryMax : List LkLevel → LkLevel
  | [] => .zero
  | x :: rest => rest.foldl LkLevel.max x

@[expose] def lkMkIMaxAux (u v : LkLevel) : LkLevel :=
  if v == .zero then .zero
  else if u == .zero || u == .succ .zero then v
  else if u == v then u
  else .imax u v

@[expose] def lkFlattenMax : LkLevel → List LkLevel
  | .max a b => lkFlattenMax a ++ lkFlattenMax b
  | y => [y]

@[expose] def lkFinishMax (args : List LkLevel) (k : Nat) : LkLevel :=
  let dedup := lkDropSubsumedExplicit (lkDedupMaxArgs (lkSortLevels args))
  lkMkNaryMax (dedup.map (fun x => x.addOffset k))

/-- Pure universe-level normalizer matching upstream `Lean.Level.normalize` (`Lean/Level.lean:381`)
and `Core/Level.lean:lk_level_normalize` (distributes `.succ` over `.max`, rewrites `isNeverZero`
`.imax` to `.max` with `addOffset ... k` applied outside `max`, flattens/sorts/deduplicates
`.max` arguments left-associatively, and drops subsumed constants). -/
@[expose] def LkLevel.normalize (u : LkLevel) : LkLevel :=
  let k := u.getOffset
  match _h : u.getLevelOffset with
  | .max l1 l2 =>
    lkFinishMax (lkFlattenMax l1.normalize ++ lkFlattenMax l2.normalize) k
  | .imax l1 l2 =>
    if l2.isNeverZero then
      (lkFinishMax (lkFlattenMax l1.normalize ++ lkFlattenMax l2.normalize) 0).addOffset k
    else
      (lkMkIMaxAux l1.normalize l2.normalize).addOffset k
  | _ => u
termination_by sizeOf u
decreasing_by
  all_goals
    have hle := lkLevel_getLevelOffset_sizeOf_le u
    rw [_h] at hle
    simp only [LkLevel.max.sizeOf_spec, LkLevel.imax.sizeOf_spec] at hle
    omega

@[expose] def LkLevel.geqCore (u v : LkLevel) : Bool :=
  if u == v then true
  else
    match u, v with
    | _, .zero => true
    | u, .max v1 v2 => LkLevel.geqCore u v1 && LkLevel.geqCore u v2
    | .max u1 u2, .imax v1 v2 =>
      LkLevel.geqCore u1 (.imax v1 v2) || LkLevel.geqCore u2 (.imax v1 v2) ||
        (LkLevel.geqCore (.max u1 u2) v1 && LkLevel.geqCore (.max u1 u2) v2)
    | .max u1 u2, v =>
      LkLevel.geqCore u1 v || LkLevel.geqCore u2 v ||
        (let v' := v.getLevelOffset
         ((LkLevel.max u1 u2).getLevelOffset == v' || v' == .zero) &&
           (LkLevel.max u1 u2).getOffset ≥ v.getOffset)
    | .imax _ u2, v => LkLevel.geqCore u2 v
    | .succ u', .succ v' => LkLevel.geqCore u' v'
    | u, .imax v1 v2 => LkLevel.geqCore u v1 && LkLevel.geqCore u v2
    | u, v =>
      let v' := v.getLevelOffset
      (u.getLevelOffset == v' || v' == .zero) && u.getOffset ≥ v.getOffset
termination_by sizeOf u + sizeOf v

/-- Atomic sublevel produced by Lean `4.38.0` `Lean.Level.Canonical.normalizeAux`
(`Lean/Level.lean:483-501`): either a constant `C(path, k)` (`var = none`) or a variable
`V(path, v, k)` (`var = some v`). -/
structure LkCanonAtom where
  var  : Option LkName
  k    : Nat
  path : List LkName
  deriving DecidableEq, Repr

/-- Condition-set inclusion `p2 ⊆ p1` over `LkName` lists. -/
@[expose] def lkCanonPathSubset (p2 p1 : List LkName) : Bool :=
  p2.all (fun n => p1.contains n)

/-- Atomic sublevel dominance matching Theorem 39 of Géran / `Lean.Level.Canonical.NormLevel.le`
(`Lean/Level.lean:542-561`):
`C(E, L) ≤ C(F, K) ↔ F ⊆ E ∧ L ≤ K`, `C(E, L) ≤ V(F, x, K) ↔ F ⊆ E ∧ L ≤ K + 1`,
`V(E, x, L) ≤ V(F, y, K) ↔ F ⊆ E ∧ x = y ∧ L ≤ K`. -/
@[expose] def LkCanonAtom.le (a1 a2 : LkCanonAtom) : Bool :=
  match a1.var, a2.var with
  | none, none => decide (a1.k ≤ a2.k) && lkCanonPathSubset a2.path a1.path
  | none, some _ => decide (a1.k ≤ a2.k + 1) && lkCanonPathSubset a2.path a1.path
  | some v1, some v2 => v1 == v2 && decide (a1.k ≤ a2.k) && lkCanonPathSubset a2.path a1.path
  | some _, none => false

@[expose] def lkCanonAddConst (k : Nat) (path : List LkName)
    (acc : List LkCanonAtom) : List LkCanonAtom :=
  if k = 0 || (k = 1 && !path.isEmpty) then acc
  else acc ++ [⟨none, k, path⟩]

@[expose] def lkCanonEmitVar (v : LkName) (k : Nat) (path : List LkName)
    (acc : List LkCanonAtom) : List LkCanonAtom :=
  if path.contains v then
    if k = 0 then acc else acc ++ [⟨some v, k, path⟩]
  else
    let acc1 := lkCanonAddConst k path acc
    acc1 ++ [⟨some v, k, path ++ [v]⟩]

/-- Simultaneous `(expand l, fun exp_u => expandIMax u l)` via single-arg structural recursion
(computable, non-mutual, 0 `WellFounded` overhead). -/
@[expose] def lkCanonExpandPair : LkLevel →
    (List LkName → Nat → List LkCanonAtom → List LkCanonAtom) ×
    ((List LkName → Nat → List LkCanonAtom → List LkCanonAtom) →
      List LkName → Nat → List LkCanonAtom → List LkCanonAtom)
  | .zero =>
    (fun path k acc => lkCanonAddConst k path acc,
     fun _ path k acc => lkCanonAddConst k path acc)
  | .succ u =>
    let ih := lkCanonExpandPair u
    (fun path k acc => ih.1 path (k + 1) acc,
     fun expU path k acc => ih.1 path (k + 1) (expU path k acc))
  | .max u v =>
    let ih1 := lkCanonExpandPair u
    let ih2 := lkCanonExpandPair v
    (fun path k acc => ih2.1 path k (ih1.1 path k acc),
     fun expU path k acc => ih2.2 expU path k (ih1.2 expU path k acc))
  | .imax u v =>
    let ih1 := lkCanonExpandPair u
    let ih2 := lkCanonExpandPair v
    (fun path k acc => ih2.2 ih1.1 path k acc,
     fun expU path k acc => ih2.2 ih1.1 path k (ih2.2 expU path k acc))
  | .param nm | .mvar nm =>
    (fun path k acc => lkCanonEmitVar nm k path acc,
     fun expU path k acc =>
       let acc1 := lkCanonEmitVar nm k path acc
       let path' := if path.contains nm then path else path ++ [nm]
       expU path' k acc1)

/-- Flat-atom expansion of Lean `4.38.0` `Lean.Level.Canonical.normalizeAux`
(`Lean/Level.lean:483-501`). -/
@[expose] def lkCanonExpand (l : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) : List LkCanonAtom :=
  (lkCanonExpandPair l).1 path k acc

/-- Flat-atom expansion of `imax u v` matching `Lean.Level.Canonical.normalizeAux`
(`Lean/Level.lean:485,488-496`). -/
@[expose] def lkCanonExpandIMax (u v : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) : List LkCanonAtom :=
  (lkCanonExpandPair v).2 (lkCanonExpand u) path k acc

@[simp] theorem lkCanonExpand_zero (path : List LkName) (k : Nat) (acc : List LkCanonAtom) :
    lkCanonExpand .zero path k acc = lkCanonAddConst k path acc := rfl
@[simp] theorem lkCanonExpand_succ (u : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpand (.succ u) path k acc = lkCanonExpand u path (k + 1) acc := rfl
@[simp] theorem lkCanonExpand_max (u v : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpand (.max u v) path k acc = lkCanonExpand v path k (lkCanonExpand u path k acc) := rfl
@[simp] theorem lkCanonExpand_param (nm : LkName) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpand (.param nm) path k acc = lkCanonEmitVar nm k path acc := rfl
@[simp] theorem lkCanonExpand_mvar (nm : LkName) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpand (.mvar nm) path k acc = lkCanonEmitVar nm k path acc := rfl
@[simp] theorem lkCanonExpand_imax (u v : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpand (.imax u v) path k acc = lkCanonExpandIMax u v path k acc := rfl

@[simp] theorem lkCanonExpandIMax_zero (u : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpandIMax u .zero path k acc = lkCanonAddConst k path acc := rfl
@[simp] theorem lkCanonExpandIMax_succ (u v' : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpandIMax u (.succ v') path k acc =
      lkCanonExpand v' path (k + 1) (lkCanonExpand u path k acc) := rfl
@[simp] theorem lkCanonExpandIMax_max (u v1 v2 : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpandIMax u (.max v1 v2) path k acc =
      lkCanonExpandIMax u v2 path k (lkCanonExpandIMax u v1 path k acc) := rfl
@[simp] theorem lkCanonExpandIMax_imax (u v1 v2 : LkLevel) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpandIMax u (.imax v1 v2) path k acc =
      lkCanonExpandIMax v1 v2 path k (lkCanonExpandIMax u v2 path k acc) := rfl
@[simp] theorem lkCanonExpandIMax_param (u : LkLevel) (nm : LkName) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpandIMax u (.param nm) path k acc =
      lkCanonExpand u (if path.contains nm then path else path ++ [nm]) k
        (lkCanonEmitVar nm k path acc) := rfl
@[simp] theorem lkCanonExpandIMax_mvar (u : LkLevel) (nm : LkName) (path : List LkName) (k : Nat)
    (acc : List LkCanonAtom) :
    lkCanonExpandIMax u (.mvar nm) path k acc =
      lkCanonExpand u (if path.contains nm then path else path ++ [nm]) k
        (lkCanonEmitVar nm k path acc) := rfl

/-- Flat-atom Lean `4.38.0` `Canonical.NormLevel.le`: every atomic sublevel of `l1` is dominated
by some atomic sublevel of `l2` (`Lean/Level.lean:542-561`). -/
@[expose] def LkLevel.canonLe (l1 l2 : LkLevel) : Bool :=
  let a1 := lkCanonExpand l1 [] 0 []
  let a2 := lkCanonExpand l2 [] 0 []
  a1.all (fun x => a2.any (fun y => x.le y))

/-- Normalized universe comparison matching upstream Lean `4.38.0` `Lean.Level.geq`
(`Lean/Level.lean:797-817`) with `Level.Canonical` fallback. -/
@[expose] def LkLevel.isGeq (u v : LkLevel) : Bool :=
  u == v || u.normalize.geqCore v.normalize || v.normalize.canonLe u.normalize

/-- Normalized universe equivalence matching upstream Lean `4.38.0` `Lean.Level.isEquiv`
(`Lean/Level.lean:568-581`) and `Core/Level.lean:lk_level_is_equivalent`. -/
@[expose] def LkLevel.isEquivalent (u v : LkLevel) : Bool :=
  u == v || u.normalize == v.normalize || (u.isGeq v && v.isGeq u)

/-- First undefined universe parameter in `u` not listed in `ps` (`level.cpp:249-259`). -/
@[expose] def LkLevel.getUndefParam (u : LkLevel) (ps : List LkName) : Option LkName :=
  if !u.structHasParam then none
  else match u with
  | .zero => none
  | .mvar _ => none
  | .param n => if ps.contains n then none else some n
  | .succ v => v.getUndefParam ps
  | .max v1 v2 => (v1.getUndefParam ps).orElse (fun _ => v2.getUndefParam ps)
  | .imax v1 v2 => (v1.getUndefParam ps).orElse (fun _ => v2.getUndefParam ps)

@[expose] def lkLookupParam : List LkName → List LkLevel → LkName → Option LkLevel
  | p :: ps, u :: us, target => if p == target then some u else lkLookupParam ps us target
  | _, _, _ => none

@[expose] def LkLevel.substParams (u : LkLevel) (ps : List LkName) (vs : List LkLevel) : LkLevel :=
  if !u.structHasParam || ps.isEmpty || vs.isEmpty then u
  else match u with
  | .zero => .zero
  | .succ v => .succ (v.substParams ps vs)
  | .max v1 v2 => LkLevel.mkMax (v1.substParams ps vs) (v2.substParams ps vs)
  | .imax v1 v2 => LkLevel.mkIMax (v1.substParams ps vs) (v2.substParams ps vs)
  | .param n => (lkLookupParam ps vs n).getD (.param n)
  | .mvar n => .mvar n

@[expose] def lkListLevelHash (us : List LkLevel) : BitVec 64 :=
  us.foldl (fun acc u => lkMixHash acc (lkLvlDataHash u.data)) 7#64

inductive LkLiteral where
  | natVal (n : Nat)
  | strVal (s : List UInt8)
  deriving DecidableEq, Repr

@[expose] def LkLiteral.hash : LkLiteral → BitVec 64
  | .natVal n => lkNatHash n
  | .strVal s => lkHashStrBytes s 11#64

inductive LkBinderInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving DecidableEq, Repr

@[expose] def LkBinderInfo.toU8 : LkBinderInfo → BitVec 8
  | .default => 0#8
  | .implicit => 1#8
  | .strictImplicit => 2#8
  | .instImplicit => 3#8

structure LkSubstringRaw where
  str      : List UInt8
  startPos : Nat
  stopPos  : Nat
  deriving DecidableEq, Repr

@[expose] def lkSubstringRepairPos (bs : List UInt8) (pos : Nat) : Nat :=
  if pos < bs.length then
    if ((bs.getD pos 0) &&& 0xC0) != 0x80 then pos else bs.length
  else bs.length

@[expose] def LkSubstringRaw.slice (ss : LkSubstringRaw) : List UInt8 :=
  let b := lkSubstringRepairPos ss.str ss.startPos
  let e := lkSubstringRepairPos ss.str ss.stopPos
  (ss.str.drop b).take (e - b)

@[expose] def LkSubstringRaw.beq (a b : LkSubstringRaw) : Bool :=
  a.slice == b.slice

inductive LkSourceInfo where
  | original (leading : LkSubstringRaw) (pos : Nat) (trailing : LkSubstringRaw) (endPos : Nat)
  | synthetic (pos endPos : Nat) (canonical : Bool)
  | none
  deriving DecidableEq, Repr

inductive LkSyntaxPreresolved where
  | namespace (ns : LkName)
  | decl (name : LkName) (fields : List (List UInt8))
  deriving DecidableEq, Repr

inductive LkSyntax where
  | missing
  | node (info : LkSourceInfo) (kind : LkName) (args : List LkSyntax)
  | atom (info : LkSourceInfo) (val : List UInt8)
  | ident (info : LkSourceInfo) (rawVal : LkSubstringRaw) (val : LkName)
      (preresolved : List LkSyntaxPreresolved)
  deriving Repr

mutual
@[expose] def LkSyntax.decEq : (a b : LkSyntax) → Decidable (a = b)
  | .missing, .missing => isTrue rfl
  | .node i1 k1 a1, .node i2 k2 a2 =>
    match _root_.decEq i1 i2, _root_.decEq k1 k2, LkSyntax.decEqList a1 a2 with
    | isTrue hi, isTrue hk, isTrue ha => isTrue (by subst hi; subst hk; subst ha; rfl)
    | isFalse h, _, _ => isFalse (fun he => h (by injection he))
    | _, isFalse h, _ => isFalse (fun he => h (by injection he))
    | _, _, isFalse h => isFalse (fun he => h (by injection he))
  | .atom i1 v1, .atom i2 v2 =>
    match _root_.decEq i1 i2, _root_.decEq v1 v2 with
    | isTrue hi, isTrue hv => isTrue (by subst hi; subst hv; rfl)
    | isFalse h, _ => isFalse (fun he => h (by injection he))
    | _, isFalse h => isFalse (fun he => h (by injection he))
  | .ident i1 r1 v1 p1, .ident i2 r2 v2 p2 =>
    match _root_.decEq i1 i2, _root_.decEq r1 r2, _root_.decEq v1 v2, _root_.decEq p1 p2 with
    | isTrue hi, isTrue hr, isTrue hv, isTrue hp =>
      isTrue (by subst hi; subst hr; subst hv; subst hp; rfl)
    | isFalse h, _, _, _ => isFalse (fun he => h (by injection he))
    | _, isFalse h, _, _ => isFalse (fun he => h (by injection he))
    | _, _, isFalse h, _ => isFalse (fun he => h (by injection he))
    | _, _, _, isFalse h => isFalse (fun he => h (by injection he))
  | .missing, .node _ _ _ | .missing, .atom _ _ | .missing, .ident _ _ _ _
  | .node _ _ _, .missing | .node _ _ _, .atom _ _ | .node _ _ _, .ident _ _ _ _
  | .atom _ _, .missing | .atom _ _, .node _ _ _ | .atom _ _, .ident _ _ _ _
  | .ident _ _ _ _, .missing | .ident _ _ _ _, .node _ _ _ | .ident _ _ _ _, .atom _ _ =>
    isFalse (fun h => by cases h)

@[expose] def LkSyntax.decEqList : (a b : List LkSyntax) → Decidable (a = b)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
    match LkSyntax.decEq x y, LkSyntax.decEqList xs ys with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h, _ => isFalse (fun he => h (by injection he))
    | _, isFalse h => isFalse (fun he => h (by injection he))
  | [], _ :: _ | _ :: _, [] => isFalse (fun h => by cases h)
end

instance : DecidableEq LkSyntax := LkSyntax.decEq

mutual
/-- Upstream-faithful structural `Syntax.structEq` (compares modulo `SourceInfo` and compares
`Substring.Raw` by repaired byte slice, matching `Init/Meta/Defs.lean:520` and `lk_syntax_eq`). -/
@[expose] def LkSyntax.beq : LkSyntax → LkSyntax → Bool
  | .missing, .missing => true
  | .node _ k1 as1, .node _ k2 as2 => k1 == k2 && LkSyntax.beqList as1 as2
  | .atom _ v1, .atom _ v2 => v1 == v2
  | .ident _ r1 v1 p1, .ident _ r2 v2 p2 => r1.beq r2 && v1 == v2 && p1 == p2
  | _, _ => false

@[expose] def LkSyntax.beqList : List LkSyntax → List LkSyntax → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.beq y && LkSyntax.beqList xs ys
  | _, _ => false
end

inductive LkDataValue where
  | ofString (s : List UInt8)
  | ofBool (b : Bool)
  | ofName (n : LkName)
  | ofNat (n : Nat)
  | ofInt (i : Int)
  | ofSyntax (s : LkSyntax)
  deriving DecidableEq, Repr

@[expose] def LkDataValue.beq : LkDataValue → LkDataValue → Bool
  | .ofString s1, .ofString s2 => s1 == s2
  | .ofBool b1, .ofBool b2 => b1 == b2
  | .ofName n1, .ofName n2 => n1 == n2
  | .ofNat n1, .ofNat n2 => n1 == n2
  | .ofInt i1, .ofInt i2 => i1 == i2
  | .ofSyntax s1, .ofSyntax s2 => s1.beq s2
  | _, _ => false

abbrev LkMData : Type := List (LkName × LkDataValue)

@[expose] def lkMDataBeq : LkMData → LkMData → Bool
  | [], [] => true
  | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && v1.beq v2 && lkMDataBeq xs ys
  | _, _ => false

/-- Pure inductive model of all **12** upstream Lean `4.37.0` `Expr` constructors. -/
inductive LkExpr where
  | bvar (idx : Nat)
  | fvar (id : LkName)
  | mvar (id : LkName)
  | sort (u : LkLevel)
  | const (n : LkName) (us : List LkLevel)
  | app (fn arg : LkExpr)
  | lam (n : LkName) (ty body : LkExpr) (bi : LkBinderInfo)
  | forallE (n : LkName) (ty body : LkExpr) (bi : LkBinderInfo)
  | letE (n : LkName) (ty val body : LkExpr) (nondep : Bool)
  | lit (l : LkLiteral)
  | mdata (md : LkMData) (e : LkExpr)
  | proj (s : LkName) (idx : Nat) (e : LkExpr)
  deriving DecidableEq, Repr

/-! ## 3. Pure Structural Predicates & Cached 64-Bit `Expr.Data` -/

@[expose] def LkExpr.structLooseBVarRange : LkExpr → Nat
  | .bvar i => i + 1
  | .fvar _ => 0
  | .mvar _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .app f a => Nat.max f.structLooseBVarRange a.structLooseBVarRange
  | .lam _ t b _ => Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1)
  | .forallE _ t b _ => Nat.max t.structLooseBVarRange (b.structLooseBVarRange - 1)
  | .letE _ t v b _ =>
    Nat.max (Nat.max t.structLooseBVarRange v.structLooseBVarRange) (b.structLooseBVarRange - 1)
  | .lit _ => 0
  | .mdata _ e => e.structLooseBVarRange
  | .proj _ _ e => e.structLooseBVarRange

@[expose] def LkExpr.structHasFVar : LkExpr → Bool
  | .bvar _ => false
  | .fvar _ => true
  | .mvar _ => false
  | .sort _ => false
  | .const _ _ => false
  | .app f a => f.structHasFVar || a.structHasFVar
  | .lam _ t b _ => t.structHasFVar || b.structHasFVar
  | .forallE _ t b _ => t.structHasFVar || b.structHasFVar
  | .letE _ t v b _ => t.structHasFVar || v.structHasFVar || b.structHasFVar
  | .lit _ => false
  | .mdata _ e => e.structHasFVar
  | .proj _ _ e => e.structHasFVar

@[expose] def LkExpr.structHasExprMVar : LkExpr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .mvar _ => true
  | .sort _ => false
  | .const _ _ => false
  | .app f a => f.structHasExprMVar || a.structHasExprMVar
  | .lam _ t b _ => t.structHasExprMVar || b.structHasExprMVar
  | .forallE _ t b _ => t.structHasExprMVar || b.structHasExprMVar
  | .letE _ t v b _ => t.structHasExprMVar || v.structHasExprMVar || b.structHasExprMVar
  | .lit _ => false
  | .mdata _ e => e.structHasExprMVar
  | .proj _ _ e => e.structHasExprMVar

@[expose] def LkExpr.structHasLevelMVar : LkExpr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .mvar _ => false
  | .sort u => u.structHasMVar
  | .const _ us => us.any LkLevel.structHasMVar
  | .app f a => f.structHasLevelMVar || a.structHasLevelMVar
  | .lam _ t b _ => t.structHasLevelMVar || b.structHasLevelMVar
  | .forallE _ t b _ => t.structHasLevelMVar || b.structHasLevelMVar
  | .letE _ t v b _ => t.structHasLevelMVar || v.structHasLevelMVar || b.structHasLevelMVar
  | .lit _ => false
  | .mdata _ e => e.structHasLevelMVar
  | .proj _ _ e => e.structHasLevelMVar

@[expose] def LkExpr.structHasLevelParam : LkExpr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .mvar _ => false
  | .sort u => u.structHasParam
  | .const _ us => us.any LkLevel.structHasParam
  | .app f a => f.structHasLevelParam || a.structHasLevelParam
  | .lam _ t b _ => t.structHasLevelParam || b.structHasLevelParam
  | .forallE _ t b _ => t.structHasLevelParam || b.structHasLevelParam
  | .letE _ t v b _ => t.structHasLevelParam || v.structHasLevelParam || b.structHasLevelParam
  | .lit _ => false
  | .mdata _ e => e.structHasLevelParam
  | .proj _ _ e => e.structHasLevelParam

@[expose] def LkExpr.structApproxDepth : LkExpr → Nat
  | .bvar _ => 0
  | .fvar _ => 0
  | .mvar _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .app f a => Nat.max f.structApproxDepth a.structApproxDepth + 1
  | .lam _ t b _ => Nat.max t.structApproxDepth b.structApproxDepth + 1
  | .forallE _ t b _ => Nat.max t.structApproxDepth b.structApproxDepth + 1
  | .letE _ t v b _ =>
    Nat.max (Nat.max t.structApproxDepth v.structApproxDepth) b.structApproxDepth + 1
  | .lit _ => 0
  | .mdata _ e => e.structApproxDepth + 1
  | .proj _ _ e => e.structApproxDepth + 1

/-- 20-bit loose-bvar-range & 24-bit level-depth well-formedness enforced by `lk_expr_mk_bvar`
and `lk_level_mk_*` (matching live Lean `4.37.0` `lean_expr_mk_data` / `lean_level_mk_data`). -/
@[expose] def LkExpr.BVarRangeBounded : LkExpr → Prop
  | .bvar i => i < lkExprMaxBvr
  | .fvar _ => True
  | .mvar _ => True
  | .sort u => u.DepthBounded
  | .const _ us => ∀ u ∈ us, u.DepthBounded
  | .app f a => f.BVarRangeBounded ∧ a.BVarRangeBounded
  | .lam _ t b _ => t.BVarRangeBounded ∧ b.BVarRangeBounded
  | .forallE _ t b _ => t.BVarRangeBounded ∧ b.BVarRangeBounded
  | .letE _ t v b _ => t.BVarRangeBounded ∧ v.BVarRangeBounded ∧ b.BVarRangeBounded
  | .lit _ => True
  | .mdata _ e => e.BVarRangeBounded
  | .proj _ _ e => e.BVarRangeBounded

/-- Exact 64-bit cached `Expr.Data` computed bottom-up from children (mirroring `lk_expr_mk_*`). -/
@[expose] def LkExpr.data : LkExpr → BitVec 64
  | .bvar i =>
    lkExprMkData ((lkMixHash 7#64 (BitVec.ofNat 64 i)).setWidth 32)
      (i + 1) 0 false false false false
  | .fvar id =>
    lkExprMkData ((lkMixHash 13#64 (lkMixHash 0#64 id.hash)).setWidth 32) 0 0 true false false false
  | .mvar id =>
    lkExprMkData ((lkMixHash 17#64 (lkMixHash 0#64 id.hash)).setWidth 32) 0 0 false true false false
  | .sort u =>
    lkExprMkData ((lkMixHash 11#64 (lkLvlDataHash u.data)).setWidth 32) 0 0
      false false (lkLvlDataHasMVar u.data) (lkLvlDataHasParam u.data)
  | .const n us =>
    lkExprMkData ((lkMixHash 5#64 (lkMixHash n.hash (lkListLevelHash us))).setWidth 32) 0 0
      false false
      (us.any (fun u => lkLvlDataHasMVar u.data))
      (us.any (fun u => lkLvlDataHasParam u.data))
  | .app f a => lkExprMkAppData f.data a.data
  | .lam _ t b _ =>
    let td := t.data
    let bd := b.data
    lkExprMkData (lkMixHash32 (lkMixHash32 29#32 (lkDataHash td)) (lkDataHash bd))
      (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1))
      (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1)
      (lkDataHasFVar td || lkDataHasFVar bd)
      (lkDataHasExprMVar td || lkDataHasExprMVar bd)
      (lkDataHasLevelMVar td || lkDataHasLevelMVar bd)
      (lkDataHasLevelParam td || lkDataHasLevelParam bd)
  | .forallE _ t b _ =>
    let td := t.data
    let bd := b.data
    lkExprMkData (lkMixHash32 (lkMixHash32 31#32 (lkDataHash td)) (lkDataHash bd))
      (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange bd - 1))
      (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth bd) + 1)
      (lkDataHasFVar td || lkDataHasFVar bd)
      (lkDataHasExprMVar td || lkDataHasExprMVar bd)
      (lkDataHasLevelMVar td || lkDataHasLevelMVar bd)
      (lkDataHasLevelParam td || lkDataHasLevelParam bd)
  | .letE _ t v b nondep =>
    let td := t.data
    let vd := v.data
    let bd := b.data
    let seed : BitVec 32 := if nondep then 41#32 else 37#32
    lkExprMkData
      (lkMixHash32 (lkMixHash32 (lkMixHash32 seed (lkDataHash td)) (lkDataHash vd)) (lkDataHash bd))
      (Nat.max (Nat.max (lkDataLooseBVarRange td) (lkDataLooseBVarRange vd))
        (lkDataLooseBVarRange bd - 1))
      (Nat.max (Nat.max (lkDataApproxDepth td) (lkDataApproxDepth vd)) (lkDataApproxDepth bd) + 1)
      (lkDataHasFVar td || lkDataHasFVar vd || lkDataHasFVar bd)
      (lkDataHasExprMVar td || lkDataHasExprMVar vd || lkDataHasExprMVar bd)
      (lkDataHasLevelMVar td || lkDataHasLevelMVar vd || lkDataHasLevelMVar bd)
      (lkDataHasLevelParam td || lkDataHasLevelParam vd || lkDataHasLevelParam bd)
  | .lit l => lkExprMkData ((lkMixHash 3#64 l.hash).setWidth 32) 0 0 false false false false
  | .mdata _ e =>
    let ed := e.data
    lkExprMkData (lkMixHash32 19#32 (lkDataHash ed))
      (lkDataLooseBVarRange ed) (lkDataApproxDepth ed + 1)
      (lkDataHasFVar ed) (lkDataHasExprMVar ed) (lkDataHasLevelMVar ed) (lkDataHasLevelParam ed)
  | .proj s i e =>
    let ed := e.data
    let pfxH := (lkMixHash 23#64 (lkMixHash s.hash (BitVec.ofNat 64 i))).setWidth 32
    lkExprMkData (lkMixHash32 pfxH (lkDataHash ed))
      (lkDataLooseBVarRange ed) (lkDataApproxDepth ed + 1)
      (lkDataHasFVar ed) (lkDataHasExprMVar ed) (lkDataHasLevelMVar ed) (lkDataHasLevelParam ed)

/-! ## 4. Pure Structural Equality & Substitution Specifications -/

@[expose] def LkExpr.eqWith (compareBI : Bool) : LkExpr → LkExpr → Bool
  | .bvar i1, .bvar i2 => i1 == i2
  | .fvar n1, .fvar n2 => n1 == n2
  | .mvar n1, .mvar n2 => n1 == n2
  | .sort u1, .sort u2 => u1 == u2
  | .const n1 us1, .const n2 us2 => n1 == n2 && us1 == us2
  | .app f1 a1, .app f2 a2 => f1.eqWith compareBI f2 && a1.eqWith compareBI a2
  | .lam n1 t1 b1 bi1, .lam n2 t2 b2 bi2 =>
    (!compareBI || (n1 == n2 && bi1 == bi2)) &&
      t1.eqWith compareBI t2 && b1.eqWith compareBI b2
  | .forallE n1 t1 b1 bi1, .forallE n2 t2 b2 bi2 =>
    (!compareBI || (n1 == n2 && bi1 == bi2)) &&
      t1.eqWith compareBI t2 && b1.eqWith compareBI b2
  | .letE n1 t1 v1 b1 nd1, .letE n2 t2 v2 b2 nd2 =>
    nd1 == nd2 && (!compareBI || n1 == n2) &&
      t1.eqWith compareBI t2 && v1.eqWith compareBI v2 && b1.eqWith compareBI b2
  | .lit l1, .lit l2 => l1 == l2
  | .mdata m1 e1, .mdata m2 e2 => lkMDataBeq m1 m2 && e1.eqWith compareBI e2
  | .proj s1 i1 e1, .proj s2 i2 e2 => s1 == s2 && i1 == i2 && e1.eqWith compareBI e2
  | _, _ => false

@[expose] def LkExpr.eqv (a b : LkExpr) : Bool := a.eqWith false b
@[expose] def LkExpr.equal (a b : LkExpr) : Bool := a.eqWith true b

@[expose] def LkExpr.liftLooseBVarsPure (e : LkExpr) (s d : Nat) : LkExpr :=
  if d = 0 then e
  else match e with
  | .bvar i => if s ≤ i then .bvar (i + d) else .bvar i
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (f.liftLooseBVarsPure s d) (a.liftLooseBVarsPure s d)
  | .lam n t b bi => .lam n (t.liftLooseBVarsPure s d) (b.liftLooseBVarsPure (s + 1) d) bi
  | .forallE n t b bi => .forallE n (t.liftLooseBVarsPure s d) (b.liftLooseBVarsPure (s + 1) d) bi
  | .letE n t v b nd =>
    .letE n (t.liftLooseBVarsPure s d) (v.liftLooseBVarsPure s d)
      (b.liftLooseBVarsPure (s + 1) d) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (e'.liftLooseBVarsPure s d)
  | .proj sn idx e' => .proj sn idx (e'.liftLooseBVarsPure s d)

@[expose] def LkExpr.hasLooseBVar (e : LkExpr) (idx : Nat) : Bool :=
  match e with
  | .bvar n => n == idx
  | .app f a => f.hasLooseBVar idx || a.hasLooseBVar idx
  | .lam _ t b _ => t.hasLooseBVar idx || b.hasLooseBVar (idx + 1)
  | .forallE _ t b _ => t.hasLooseBVar idx || b.hasLooseBVar (idx + 1)
  | .letE _ t v b _ => t.hasLooseBVar idx || v.hasLooseBVar idx || b.hasLooseBVar (idx + 1)
  | .mdata _ e' => e'.hasLooseBVar idx
  | .proj _ _ e' => e'.hasLooseBVar idx
  | _ => false

@[expose] def LkExpr.lowerLooseBVarsPure (e : LkExpr) (s d : Nat) : LkExpr :=
  if d = 0 ∨ s < d then e
  else match e with
  | .bvar i => if s ≤ i then .bvar (i - d) else .bvar i
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (f.lowerLooseBVarsPure s d) (a.lowerLooseBVarsPure s d)
  | .lam n t b bi => .lam n (t.lowerLooseBVarsPure s d) (b.lowerLooseBVarsPure (s + 1) d) bi
  | .forallE n t b bi => .forallE n (t.lowerLooseBVarsPure s d) (b.lowerLooseBVarsPure (s + 1) d) bi
  | .letE n t v b nd =>
    .letE n (t.lowerLooseBVarsPure s d) (v.lowerLooseBVarsPure s d)
      (b.lowerLooseBVarsPure (s + 1) d) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (e'.lowerLooseBVarsPure s d)
  | .proj sn idx e' => .proj sn idx (e'.lowerLooseBVarsPure s d)

/-- Pure `instantiate` with explicit `start` offset separate from binder lift depth `off`
(`instantiate.cpp:15-41`). -/
@[expose] def LkExpr.instantiateFromPure (e : LkExpr) (start off : Nat) (subst : List LkExpr)
    (rev : Bool) : LkExpr :=
  if subst.isEmpty then e
  else match e with
  | .bvar i =>
    let s1 := start + off
    if i < s1 then .bvar i
    else
      let rel := i - s1
      let n := subst.length
      if rel < n then
        let idx := if rev then n - 1 - rel else rel
        let v := subst.getD idx (.bvar 0)
        if off = 0 then v else v.liftLooseBVarsPure 0 off
      else .bvar (i - n)
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a =>
    .app (f.instantiateFromPure start off subst rev) (a.instantiateFromPure start off subst rev)
  | .lam n t b bi =>
    .lam n (t.instantiateFromPure start off subst rev)
      (b.instantiateFromPure start (off + 1) subst rev) bi
  | .forallE n t b bi =>
    .forallE n (t.instantiateFromPure start off subst rev)
      (b.instantiateFromPure start (off + 1) subst rev) bi
  | .letE n t v b nd =>
    .letE n (t.instantiateFromPure start off subst rev)
      (v.instantiateFromPure start off subst rev)
      (b.instantiateFromPure start (off + 1) subst rev) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (e'.instantiateFromPure start off subst rev)
  | .proj sn idx e' => .proj sn idx (e'.instantiateFromPure start off subst rev)

@[expose] def LkExpr.instantiatePure (e : LkExpr) (off : Nat) (subst : List LkExpr)
    (rev : Bool) : LkExpr :=
  if subst.isEmpty then e
  else match e with
  | .bvar i =>
    if i < off then .bvar i
    else
      let rel := i - off
      let n := subst.length
      if rel < n then
        let idx := if rev then n - 1 - rel else rel
        let v := subst.getD idx (.bvar 0)
        if off = 0 then v else v.liftLooseBVarsPure 0 off
      else .bvar (i - n)
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (f.instantiatePure off subst rev) (a.instantiatePure off subst rev)
  | .lam n t b bi =>
    .lam n (t.instantiatePure off subst rev) (b.instantiatePure (off + 1) subst rev) bi
  | .forallE n t b bi =>
    .forallE n (t.instantiatePure off subst rev) (b.instantiatePure (off + 1) subst rev) bi
  | .letE n t v b nd =>
    .letE n (t.instantiatePure off subst rev) (v.instantiatePure off subst rev)
      (b.instantiatePure (off + 1) subst rev) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (e'.instantiatePure off subst rev)
  | .proj sn idx e' => .proj sn idx (e'.instantiatePure off subst rev)

@[expose] def lkAbstractScan (off n : Nat) (target : LkExpr) : List LkExpr → Nat → Option Nat
  | [], _ => none
  | s :: ss, i =>
    match lkAbstractScan off n target ss (i + 1) with
    | some idx => some idx
    | none =>
      match target, s with
      | .fvar n1, .fvar n2 => if n1 == n2 then some (off + n - i - 1) else none
      | .mvar n1, .mvar n2 => if n1 == n2 then some (off + n - i - 1) else none
      | _, _ => none

@[expose] def LkExpr.abstractPure (e : LkExpr) (off : Nat) (subst : List LkExpr) : LkExpr :=
  if subst.isEmpty then e
  else match e with
  | .fvar id =>
    match lkAbstractScan off subst.length (.fvar id) subst 0 with
    | some idx => .bvar idx
    | none => .fvar id
  | .mvar id =>
    match lkAbstractScan off subst.length (.mvar id) subst 0 with
    | some idx => .bvar idx
    | none => .mvar id
  | .bvar i => .bvar i
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app (f.abstractPure off subst) (a.abstractPure off subst)
  | .lam n t b bi => .lam n (t.abstractPure off subst) (b.abstractPure (off + 1) subst) bi
  | .forallE n t b bi => .forallE n (t.abstractPure off subst) (b.abstractPure (off + 1) subst) bi
  | .letE n t v b nd =>
    .letE n (t.abstractPure off subst) (v.abstractPure off subst)
      (b.abstractPure (off + 1) subst) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (e'.abstractPure off subst)
  | .proj sn idx e' => .proj sn idx (e'.abstractPure off subst)

@[expose] def LkExpr.instantiateLParamsPure (e : LkExpr) (ps : List LkName)
    (vs : List LkLevel) : LkExpr :=
  if ps.isEmpty ∨ vs.isEmpty then e
  else match e with
  | .sort u => .sort (u.substParams ps vs)
  | .const n us => .const n (us.map (fun u => u.substParams ps vs))
  | .bvar i => .bvar i
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .app f a => .app (f.instantiateLParamsPure ps vs) (a.instantiateLParamsPure ps vs)
  | .lam n t b bi =>
    .lam n (t.instantiateLParamsPure ps vs) (b.instantiateLParamsPure ps vs) bi
  | .forallE n t b bi =>
    .forallE n (t.instantiateLParamsPure ps vs) (b.instantiateLParamsPure ps vs) bi
  | .letE n t v b nd =>
    .letE n (t.instantiateLParamsPure ps vs) (v.instantiateLParamsPure ps vs)
      (b.instantiateLParamsPure ps vs) nd
  | .lit l => .lit l
  | .mdata md e' => .mdata md (e'.instantiateLParamsPure ps vs)
  | .proj sn idx e' => .proj sn idx (e'.instantiateLParamsPure ps vs)

/-! ## 5. Two-Zone Realizations (`H_heap ∪ H_persist`), `replace_cache`, & `PtrPairSet` -/

/-- Uniform read-only view of a constructor node residing in EITHER mutable `H_heap` OR
persistent `.olean` `H_persist` (`LkTwoZoneInv = H_heap ∪ H_persist`). -/
@[expose] def LkTwoZoneCtor (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64)
    (tag : Nat) (objs : List (BitVec 64)) (scalars : List UInt8) : Prop :=
  p ≠ 0#64 ∧ isTaggedScalar p = false ∧
  ((∃ e : LkHeapObj, H p = some e ∧ e.hdr.tag.toNat = tag ∧
      e.hdr.other.toNat = objs.length ∧ e.pay = .ctor objs scalars) ∨
   (∃ po : LkPersistObj, P p = some po ∧ po.hdr.tag.toNat = tag ∧
      po.hdr.other.toNat = objs.length ∧
      ∃ pad : List UInt8, po.payBytes = objs.flatMap (scalarToBytes i64) ++ scalars ++ pad))

/-- Uniform two-zone realization of a UTF-8 `LkString` (`m_tag = 249`). -/
@[expose] def LkStringRealizes (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64)
    (bs : List UInt8) : Prop :=
  p ≠ 0#64 ∧ isTaggedScalar p = false ∧ bs.length + 1 < 2 ^ 64 ∧
  ((∃ e sz arrCap ulen, H p = some e ∧ e.hdr.tag.toNat = lkTagString ∧
      e.pay = .string sz arrCap ulen (bs ++ [0]) ∧ sz = bs.length + 1) ∨
   (∃ po arrCap ulen pad, P p = some po ∧ po.hdr.tag.toNat = lkTagString ∧
      po.payBytes =
        scalarToBytes i64 (BitVec.ofNat 64 (bs.length + 1)) ++
        scalarToBytes i64 (BitVec.ofNat 64 arrCap) ++
        scalarToBytes i64 (BitVec.ofNat 64 ulen) ++
        bs ++ [0] ++ pad))

/-- Uniform two-zone realization of a `Nat` (`≤ 2^63 - 1` scalar or `LkMpz` in `H_heap` or
`H_persist`, matching the exact `mp_alloc ++ mp_size ++ mp_d` pointer layout of `LkMpz`). -/
@[expose] def LkNatTwoZone (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64) (n : Nat) : Prop :=
  LkNatDenotes H p n ∨
  (lkMaxSmallNat < n ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ po : LkPersistObj, P p = some po ∧ po.hdr.tag.toNat = lkTagMpz ∧
    ∃ (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (pad : List UInt8),
      mpD ≠ 0#64 ∧ 0 < limbs.length ∧ limbs.length < 2 ^ 31 ∧
      mpSize = BitVec.ofNat 32 limbs.length ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n ∧
      po.mpzLimbs = some (mpD, limbs) ∧
      po.payBytes =
        scalarToBytes i32 mpAlloc ++ scalarToBytes i32 mpSize ++
        scalarToBytes i64 mpD ++ pad)

@[expose] def lkMinSmallInt : Int := -(2 ^ 31 : Int)
@[expose] def lkMaxSmallInt : Int := (2 ^ 31 : Int) - 1

@[expose] def lkMpzIntSize (z : Int) (len : Nat) : BitVec 32 :=
  if z < 0 then BitVec.ofInt 32 (-(len : Int)) else BitVec.ofNat 32 len

/-- Uniform two-zone realization of a Lean `Int` (`[-2^31, 2^31-1]` tagged scalar or signed
`LkMpz` in `H_heap` or `H_persist`, matching upstream `lean.h` LP64 `Int` ABI). -/
@[expose] def LkIntTwoZone (H : LkHeapMap) (P : LkPersistMap) (p : BitVec 64) (z : Int) : Prop :=
  (lkMinSmallInt ≤ z ∧ z ≤ lkMaxSmallInt ∧ p = lkBox ((BitVec.ofInt 32 z).setWidth 64)) ∨
  ((z < lkMinSmallInt ∨ lkMaxSmallInt < z) ∧ p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ((∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
        (limbs : List (BitVec 64)) (limbCap : Nat),
        H p = some e ∧ e.hdr.tag.toNat = lkTagMpz ∧
        e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧ mpD ≠ 0#64 ∧
        0 < limbs.length ∧ limbs.length < 2 ^ 31 ∧
        mpSize = lkMpzIntSize z limbs.length ∧
        limbs[limbs.length - 1]! ≠ 0#64 ∧ limbsVal limbs = z.natAbs) ∨
     (∃ (po : LkPersistObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
        (limbs : List (BitVec 64)) (pad : List UInt8),
        P p = some po ∧ po.hdr.tag.toNat = lkTagMpz ∧ mpD ≠ 0#64 ∧
        0 < limbs.length ∧ limbs.length < 2 ^ 31 ∧
        mpSize = lkMpzIntSize z limbs.length ∧
        limbs[limbs.length - 1]! ≠ 0#64 ∧ limbsVal limbs = z.natAbs ∧
        po.mpzLimbs = some (mpD, limbs) ∧
        po.payBytes =
          scalarToBytes i32 mpAlloc ++ scalarToBytes i32 mpSize ++
          scalarToBytes i64 mpD ++ pad)))

/-- Uniform two-zone realization of an `LkArray` header + pointer slice (`m_tag = 246`). -/
@[expose] def LkArrayPtrs (H : LkHeapMap) (P : LkPersistMap)
    (elems : List (BitVec 64)) (p : BitVec 64) : Prop :=
  p ≠ 0#64 ∧ isTaggedScalar p = false ∧
  ((∃ e arrCap, H p = some e ∧ e.hdr.tag.toNat = lkTagArray ∧
      e.pay = .array arrCap elems) ∨
   (∃ po arrCap pad, P p = some po ∧ po.hdr.tag.toNat = lkTagArray ∧
      elems.length < 2 ^ 64 ∧
      po.payBytes =
        scalarToBytes i64 (BitVec.ofNat 64 elems.length) ++
        scalarToBytes i64 (BitVec.ofNat 64 arrCap) ++
        elems.flatMap (scalarToBytes i64) ++ pad))

/-- Two-zone realization of `LkName` (`box(0)` anon, `ctor(1, 2, 8)` str, `ctor(2, 2, 8)` num). -/
@[expose] def LkName.Realizes (H : LkHeapMap) (P : LkPersistMap) : LkName → BitVec 64 → Prop
  | .anonymous, p => p = 1#64
  | .str pre s, p =>
    ∃ pp sp : BitVec 64,
      LkTwoZoneCtor H P p 1 [pp, sp] (scalarToBytes i64 (LkName.str pre s).hash) ∧
      pre.Realizes H P pp ∧ LkStringRealizes H P sp s
  | .num pre n, p =>
    ∃ pp np : BitVec 64,
      LkTwoZoneCtor H P p 2 [pp, np] (scalarToBytes i64 (LkName.num pre n).hash) ∧
      pre.Realizes H P pp ∧ LkNatTwoZone H P np n

/-- Two-zone realization of `LkLevel` (all 6 ctors + exact 64-bit `Level.Data`). -/
@[expose] def LkLevel.Realizes (H : LkHeapMap) (P : LkPersistMap) : LkLevel → BitVec 64 → Prop
  | .zero, p => p = 1#64
  | .succ u, p =>
    ∃ up : BitVec 64,
      LkTwoZoneCtor H P p 1 [up] (scalarToBytes i64 (LkLevel.succ u).data) ∧ u.Realizes H P up
  | .max u v, p =>
    ∃ up vp : BitVec 64,
      LkTwoZoneCtor H P p 2 [up, vp] (scalarToBytes i64 (LkLevel.max u v).data) ∧
      u.Realizes H P up ∧ v.Realizes H P vp
  | .imax u v, p =>
    ∃ up vp : BitVec 64,
      LkTwoZoneCtor H P p 3 [up, vp] (scalarToBytes i64 (LkLevel.imax u v).data) ∧
      u.Realizes H P up ∧ v.Realizes H P vp
  | .param n, p =>
    ∃ np : BitVec 64,
      LkTwoZoneCtor H P p 4 [np] (scalarToBytes i64 (LkLevel.param n).data) ∧ n.Realizes H P np
  | .mvar n, p =>
    ∃ np : BitVec 64,
      LkTwoZoneCtor H P p 5 [np] (scalarToBytes i64 (LkLevel.mvar n).data) ∧ n.Realizes H P np

/-- Two-zone realization of `List α` (`nil = box(0)`, `cons = ctor(1, 2, 0)`). -/
@[expose] def LkListRealizes {α : Type} (H : LkHeapMap) (P : LkPersistMap)
    (R : α → BitVec 64 → Prop) : List α → BitVec 64 → Prop
  | [], p => p = 1#64
  | a :: as, p =>
    ∃ hp tp : BitVec 64,
      LkTwoZoneCtor H P p 1 [hp, tp] [] ∧ R a hp ∧ LkListRealizes H P R as tp

/-- Two-zone realization of `LkLiteral` (`natVal = ctor(0, 1, 0)`, `strVal = ctor(1, 1, 0)`). -/
@[expose] def LkLiteral.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkLiteral → BitVec 64 → Prop
  | .natVal n, p => ∃ np : BitVec 64, LkTwoZoneCtor H P p 0 [np] [] ∧ LkNatTwoZone H P np n
  | .strVal s, p => ∃ sp : BitVec 64, LkTwoZoneCtor H P p 1 [sp] [] ∧ LkStringRealizes H P sp s

/-- Two-zone realization of `LkSubstringRaw` (`ctor(0, 3, 0)`). -/
@[expose] def LkSubstringRaw.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkSubstringRaw → BitVec 64 → Prop
  | ⟨s, b, e⟩, p =>
    ∃ sp bp ep : BitVec 64,
      LkTwoZoneCtor H P p 0 [sp, bp, ep] [] ∧
      LkStringRealizes H P sp s ∧ LkNatTwoZone H P bp b ∧ LkNatTwoZone H P ep e

/-- Two-zone realization of `LkSourceInfo` (`original = ctor(0,4,0)`, `synthetic = ctor(1,2,1)`,
`none = box(2) = 5#64`). -/
@[expose] def LkSourceInfo.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkSourceInfo → BitVec 64 → Prop
  | .original lead pos trail endPos, p =>
    ∃ lp pp tp ep : BitVec 64,
      LkTwoZoneCtor H P p 0 [lp, pp, tp, ep] [] ∧
      lead.Realizes H P lp ∧ LkNatTwoZone H P pp pos ∧
      trail.Realizes H P tp ∧ LkNatTwoZone H P ep endPos
  | .synthetic pos endPos canonical, p =>
    ∃ pp ep : BitVec 64,
      LkTwoZoneCtor H P p 1 [pp, ep] [if canonical then 1 else 0] ∧
      LkNatTwoZone H P pp pos ∧ LkNatTwoZone H P ep endPos
  | .none, p => p = 5#64

/-- Two-zone realization of `LkSyntaxPreresolved`. -/
@[expose] def LkSyntaxPreresolved.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkSyntaxPreresolved → BitVec 64 → Prop
  | .namespace ns, p =>
    ∃ np : BitVec 64, LkTwoZoneCtor H P p 0 [np] [] ∧ ns.Realizes H P np
  | .decl nm flds, p =>
    ∃ np fp : BitVec 64,
      LkTwoZoneCtor H P p 1 [np, fp] [] ∧ nm.Realizes H P np ∧
      LkListRealizes H P (fun bs q => LkStringRealizes H P q bs) flds fp

mutual
/-- Two-zone realization of `LkSyntax` (`missing = box(0)`, `node = ctor(1,3,0)`,
`atom = ctor(2,2,0)`, `ident = ctor(3,4,0)`). -/
@[expose] def LkSyntax.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkSyntax → BitVec 64 → Prop
  | .missing, p => p = 1#64
  | .node info kind args, p =>
    ∃ ip kp ap elems,
      LkTwoZoneCtor H P p 1 [ip, kp, ap] [] ∧
      info.Realizes H P ip ∧ kind.Realizes H P kp ∧
      LkArrayPtrs H P elems ap ∧ LkSyntax.RealizesList H P args elems
  | .atom info val, p =>
    ∃ ip vp,
      LkTwoZoneCtor H P p 2 [ip, vp] [] ∧
      info.Realizes H P ip ∧ LkStringRealizes H P vp val
  | .ident info rawVal val preres, p =>
    ∃ ip rp vp pp,
      LkTwoZoneCtor H P p 3 [ip, rp, vp, pp] [] ∧
      info.Realizes H P ip ∧ rawVal.Realizes H P rp ∧ val.Realizes H P vp ∧
      LkListRealizes H P (LkSyntaxPreresolved.Realizes H P) preres pp

@[expose] def LkSyntax.RealizesList (H : LkHeapMap) (P : LkPersistMap) :
    List LkSyntax → List (BitVec 64) → Prop
  | [], [] => True
  | s :: ss, p :: ps => s.Realizes H P p ∧ LkSyntax.RealizesList H P ss ps
  | _, _ => False
end

/-- Two-zone realization of `LkDataValue` (`KVMap` entries, covering full `Int` and `Syntax`). -/
@[expose] def LkDataValue.Realizes (H : LkHeapMap) (P : LkPersistMap) :
    LkDataValue → BitVec 64 → Prop
  | .ofString s, p => ∃ sp, LkTwoZoneCtor H P p 0 [sp] [] ∧ LkStringRealizes H P sp s
  | .ofBool b, p => LkTwoZoneCtor H P p 1 [] [if b then 1 else 0]
  | .ofName n, p => ∃ np, LkTwoZoneCtor H P p 2 [np] [] ∧ n.Realizes H P np
  | .ofNat n, p => ∃ np, LkTwoZoneCtor H P p 3 [np] [] ∧ LkNatTwoZone H P np n
  | .ofInt z, p => ∃ ip, LkTwoZoneCtor H P p 4 [ip] [] ∧ LkIntTwoZone H P ip z
  | .ofSyntax s, p => ∃ sp, LkTwoZoneCtor H P p 5 [sp] [] ∧ s.Realizes H P sp

@[expose] def LkMDataEntryRealizes (H : LkHeapMap) (P : LkPersistMap) :
    (LkName × LkDataValue) → BitVec 64 → Prop
  | (k, v), p =>
    ∃ kp vp, LkTwoZoneCtor H P p 0 [kp, vp] [] ∧ k.Realizes H P kp ∧ v.Realizes H P vp

/-- Two-zone realization of all **12** `LkExpr` constructors with exact 64-bit `Expr.Data` at
scalar offset `+0` and `BinderInfo`/`nondep` at scalar offset `+8`! -/
@[expose] def LkExpr.Realizes (H : LkHeapMap) (P : LkPersistMap) : LkExpr → BitVec 64 → Prop
  | .bvar i, p =>
    ∃ ip : BitVec 64,
      LkTwoZoneCtor H P p 0 [ip] (scalarToBytes i64 (LkExpr.bvar i).data) ∧
      LkNatTwoZone H P ip i ∧ i < lkExprMaxBvr
  | .fvar id, p =>
    ∃ np : BitVec 64,
      LkTwoZoneCtor H P p 1 [np] (scalarToBytes i64 (LkExpr.fvar id).data) ∧ id.Realizes H P np
  | .mvar id, p =>
    ∃ np : BitVec 64,
      LkTwoZoneCtor H P p 2 [np] (scalarToBytes i64 (LkExpr.mvar id).data) ∧ id.Realizes H P np
  | .sort u, p =>
    ∃ up : BitVec 64,
      LkTwoZoneCtor H P p 3 [up] (scalarToBytes i64 (LkExpr.sort u).data) ∧
      u.Realizes H P up ∧ u.DepthBounded
  | .const n us, p =>
    ∃ np usp : BitVec 64,
      LkTwoZoneCtor H P p 4 [np, usp] (scalarToBytes i64 (LkExpr.const n us).data) ∧
      n.Realizes H P np ∧ LkListRealizes H P (LkLevel.Realizes H P) us usp ∧
      (∀ u ∈ us, u.DepthBounded)
  | .app f a, p =>
    ∃ fp ap : BitVec 64,
      LkTwoZoneCtor H P p 5 [fp, ap] (scalarToBytes i64 (LkExpr.app f a).data) ∧
      f.Realizes H P fp ∧ a.Realizes H P ap
  | .lam n t b bi, p =>
    ∃ np tp bp : BitVec 64,
      LkTwoZoneCtor H P p 6 [np, tp, bp]
        (scalarToBytes i64 (LkExpr.lam n t b bi).data ++ [bi.toU8.toNat.toUInt8]) ∧
      n.Realizes H P np ∧ t.Realizes H P tp ∧ b.Realizes H P bp
  | .forallE n t b bi, p =>
    ∃ np tp bp : BitVec 64,
      LkTwoZoneCtor H P p 7 [np, tp, bp]
        (scalarToBytes i64 (LkExpr.forallE n t b bi).data ++ [bi.toU8.toNat.toUInt8]) ∧
      n.Realizes H P np ∧ t.Realizes H P tp ∧ b.Realizes H P bp
  | .letE n t v b nd, p =>
    ∃ np tp vp bp : BitVec 64,
      LkTwoZoneCtor H P p 8 [np, tp, vp, bp]
        (scalarToBytes i64 (LkExpr.letE n t v b nd).data ++ [if nd then 1 else 0]) ∧
      n.Realizes H P np ∧ t.Realizes H P tp ∧ v.Realizes H P vp ∧ b.Realizes H P bp
  | .lit l, p =>
    ∃ lp : BitVec 64,
      LkTwoZoneCtor H P p 9 [lp] (scalarToBytes i64 (LkExpr.lit l).data) ∧ l.Realizes H P lp
  | .mdata md e, p =>
    ∃ mp ep : BitVec 64,
      LkTwoZoneCtor H P p 10 [mp, ep] (scalarToBytes i64 (LkExpr.mdata md e).data) ∧
      LkListRealizes H P (LkMDataEntryRealizes H P) md mp ∧ e.Realizes H P ep
  | .proj sn idx e, p =>
    ∃ sp ip ep : BitVec 64,
      LkTwoZoneCtor H P p 11 [sp, ip, ep] (scalarToBytes i64 (LkExpr.proj sn idx e).data) ∧
      sn.Realizes H P sp ∧ LkNatTwoZone H P ip idx ∧ e.Realizes H P ep

/-! ### `LkReplaceCache` & `LkPtrPairSet` Soundness Invariants -/

structure LkRepEntryVal where
  key    : BitVec 64
  offset : BitVec 32
  pad    : BitVec 32
  val    : BitVec 64
  deriving DecidableEq, Repr

@[expose] def lkRepHash (key : BitVec 64) (off : BitVec 32) : BitVec 64 :=
  let h := ((key >>> 3) ^^^ (off.setWidth 64 * 0x9e3779b97f4a7c15#64)) * 0xbf58476d1ce4e5b9#64
  h ^^^ (h >>> 31)

@[expose] def LkRepEntryVal.atPtr (p : BitVec 64) (e : LkRepEntryVal) : Mem 64 → Prop :=
  cell64 p e.key ⋆ cell (t := i32) (p + 8#64) e.offset ⋆
  cell (t := i32) (p + 12#64) e.pad ⋆ cell64 (p + 16#64) e.val

@[expose] def lkRepEntriesMem (base : BitVec 64) : List LkRepEntryVal → Mem 64 → Prop
  | [] => emp
  | e :: es => e.atPtr base ⋆ lkRepEntriesMem (base + 24#64) es

/-- Spatial layout of `LkReplaceCache` (`408` B) in inline 16-slot mode (`entries == c`). -/
@[expose] def lkRepCacheInlineMem (c : BitVec 64) (slots : List LkRepEntryVal) (len : Nat) :
    Mem 64 → Prop :=
  fun m =>
    slots.length = 16 ∧
    (lkRepEntriesMem c slots ⋆
     cell64 (c + 384#64) c ⋆
     cell64 (c + 392#64) 15#64 ⋆
     cell64 (c + 400#64) (BitVec.ofNat 64 len)) m

/-- Soundness invariant for a `replace_cache` backing a pure transformation `f : Nat → LkExpr →
LkExpr` under immutable input two-zone heap `(H_in, P)` and output heap `(H_out, P)`. -/
@[expose] def ReplaceCacheInv (f : Nat → LkExpr → LkExpr)
    (H_in H_out : LkHeapMap) (P : LkPersistMap) (slots : List LkRepEntryVal) : Prop :=
  ∀ ent ∈ slots, ent.key ≠ 0#64 →
    ∃ e : LkExpr, LkExpr.Realizes H_in P e ent.key ∧
      LkExpr.Realizes H_out P (f ent.offset.toNat e) ent.val

/-- Pure linear-probe lookup matching `lk_rep_cache_lookup` on a table of size `cap = mask + 1`. -/
@[expose] def lkRepProbeLookup (slots : List LkRepEntryVal) (mask : Nat)
    (key : BitVec 64) (off : BitVec 32) (idx : Nat) : Nat → BitVec 64
  | 0 => 0#64
  | fuel + 1 =>
    match slots[idx]? with
    | none => 0#64
    | some ent =>
      if ent.key = 0#64 then 0#64
      else if ent.key = key ∧ ent.offset = off then ent.val
      else lkRepProbeLookup slots mask key off ((idx + 1) &&& mask) fuel

/-- Soundness invariant for `LkPtrPairSet` DAG memoization inside `expr_eq_fn`: every cached
pointer pair `(a, b)` denotes structurally equal expressions under `(H, P)`! -/
@[expose] def PtrPairSetEqInv (compareBI : Bool) (H : LkHeapMap) (P : LkPersistMap)
    (pairs : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ ab ∈ pairs, ∀ ea eb : LkExpr,
    LkExpr.Realizes H P ea ab.1 → LkExpr.Realizes H P eb ab.2 →
      ea.eqWith compareBI eb = true

/-! ## 6. Exit-Insensitive (`Spec.XFree`) WP Function Contracts -/

@[expose] def lkMixHashSpec : Spec [i64, i64] [i64] :=
  fun (h, k, ()) m Q _ => Q (lkMixHash h k, ()) m

@[expose] def lkMixHash32Spec : Spec [i32, i32] [i32] :=
  fun (h, k, ()) m Q _ => Q (lkMixHash32 h k, ()) m

@[expose] def lkNatHashSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o = true then
      Q (lkUnbox o, ()) m
    else
      ∃ (mpSize : BitVec 32) (mpD : BitVec 64) (limbs : List (BitVec 64)) (R : Mem 64 → Prop),
        if mpSize.sle 0#32 = true then
          (cell (t := i32) (o + 12#64) mpSize ⋆ R) m ∧ Q (0#64, ()) m
        else
          mpSize.toNat = limbs.length ∧ limbs.length < 2 ^ 31 ∧
          (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆
            array64 mpD limbs ⋆ R) m ∧
          Q (lkHashLimbs limbs, ()) m

@[expose] def lkNameNumHashPartSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o = true then
      Q (lkUnbox o, ()) m
    else
      ∃ (mpSize : BitVec 32) (mpD : BitVec 64) (R : Mem 64 → Prop),
        if mpSize = 1#32 then
          ∃ (l0 : BitVec 64),
            (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆ cell64 mpD l0 ⋆ R) m ∧
            Q (l0, ()) m
        else
          (cell (t := i32) (o + 12#64) mpSize ⋆ R) m ∧ Q (17#64, ()) m

@[expose] def lkNameAnonSpec : Spec [] [i64] :=
  fun () m Q _ => Q (1#64, ()) m

@[expose] def lkNameHashSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    if isTaggedScalar n = true then
      Q (1723#64, ()) m
    else
      ∃ (h : BitVec 64) (R : Mem 64 → Prop),
        (cell64 (n + 24#64) h ⋆ R) m ∧ Q (h, ()) m

@[expose] def lkListNilSpec : Spec [] [i64] :=
  fun () m Q _ => Q (1#64, ()) m

@[expose] def lkListHeadSpec : Spec [i64] [i64] :=
  fun (l, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 (l + 8#64) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkListTailSpec : Spec [i64] [i64] :=
  fun (l, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 (l + 16#64) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkLevelMkDataSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (h, dp, hm, hp, ()) m Q _ =>
    Q (lkLevelMkData h dp.toNat ((hm &&& 1#32) == 1#32) ((hp &&& 1#32) == 1#32), ()) m

@[expose] def lkLevelZeroSpec : Spec [] [i64] :=
  fun () m Q _ => Q (1#64, ()) m

@[expose] def lkExprDataSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (d : BitVec 64) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆
       cell64 (o + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m ∧
      Q (d, ()) m

@[expose] def lkLevelDataSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    if isTaggedScalar u = true then
      Q (2221#64, ()) m
    else
      ∃ (hdr : LeanObjHdr) (d : BitVec 64) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr u hdr ⋆
         cell64 (u + 8#64 + (hdr.other.setWidth 64 <<< 3)) d ⋆ R) m ∧
        Q (d, ()) m

@[expose] def lkLevelHashSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    lkLevelDataSpec (u, ()) m (fun (d, ()) m' => Q (lkLvlDataHash d, ()) m') (fun _ _ _ _ => False)

@[expose] def lkLevelDepthSpec : Spec [i64] [i64] :=
  fun (u, ()) m Q _ =>
    lkLevelDataSpec (u, ()) m (fun (d, ()) m' => Q (d >>> 40, ()) m') (fun _ _ _ _ => False)

@[expose] def lkLevelHasMVarSpec : Spec [i64] [i32] :=
  fun (u, ()) m Q _ =>
    lkLevelDataSpec (u, ()) m
      (fun (d, ()) m' => Q (if lkLvlDataHasMVar d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkLevelHasParamSpec : Spec [i64] [i32] :=
  fun (u, ()) m Q _ =>
    lkLevelDataSpec (u, ()) m
      (fun (d, ()) m' => Q (if lkLvlDataHasParam d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprMkDataSpec : Spec [i32, i64, i32, i32] [i64] :=
  fun (h, bvr, depth, flags, ()) m Q _ =>
    Q (lkExprMkDataFlags h bvr.toNat depth.toNat flags, ()) m

@[expose] def lkExprMkAppDataSpec : Spec [i64, i64] [i64] :=
  fun (fd, ad, ()) m Q _ => Q (lkExprMkAppData fd ad, ()) m

@[expose] def lkExprHashSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m (fun (d, ()) m' => Q (lkDataHash d, ()) m') (fun _ _ _ _ => False)

@[expose] def lkExprApproxDepthSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (BitVec.ofNat 32 (lkDataApproxDepth d), ()) m') (fun _ _ _ _ => False)

@[expose] def lkExprHasFVarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (if lkDataHasFVar d then 1#32 else 0#32, ()) m') (fun _ _ _ _ => False)

@[expose] def lkExprHasExprMVarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (if lkDataHasExprMVar d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprHasLevelMVarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (if lkDataHasLevelMVar d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprHasLevelParamSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (if lkDataHasLevelParam d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprHasMVarSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' =>
        Q (if lkDataHasExprMVar d || lkDataHasLevelMVar d then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprLooseBVarRangeSpec : Spec [i64] [i64] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (BitVec.ofNat 64 (lkDataLooseBVarRange d), ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprHasLooseBVarsSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    lkExprDataSpec (e, ()) m
      (fun (d, ()) m' => Q (if lkDataLooseBVarRange d ≠ 0 then 1#32 else 0#32, ()) m')
      (fun _ _ _ _ => False)

@[expose] def lkExprBinderInfoSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    isTaggedScalar e = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      if hdr.tag = 6#8 ∨ hdr.tag = 7#8 then
        ∃ (bi : BitVec 8),
          (LeanObjHdr.bytesRep.atPtr e hdr ⋆ cell (t := i8) (e + 40#64) bi ⋆ R) m ∧
          Q (bi.setWidth 32, ()) m
      else
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧ Q (0#32, ()) m

@[expose] def lkExprLetNondepSpec : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    isTaggedScalar e = false ∧
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      if hdr.tag = 8#8 then
        ∃ (nd : BitVec 8),
          (LeanObjHdr.bytesRep.atPtr e hdr ⋆ cell (t := i8) (e + 48#64) nd ⋆ R) m ∧
          Q (nd.setWidth 32, ()) m
      else
        (LeanObjHdr.bytesRep.atPtr e hdr ⋆ R) m ∧ Q (0#32, ()) m

/-- `lk_is_likely_unshared(e)` matching upstream `expr.h:373-375`: returns `1` for ST-exclusive
(`m_rc == 1`) OR MT-unique (`m_rc == -1 = 0xFFFFFFFF`), `0` for scalars and shared/persistent. -/
@[expose] def lkIsLikelyUnsharedSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o = true then
      Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        Q (if hdr.rc = 1#32 ∨ hdr.rc = 0xFFFFFFFF#32 then 1#32 else 0#32, ()) m

@[expose] def lkRepHashSpec : Spec [i64, i32] [i64] :=
  fun (key, off, ()) m Q _ => Q (lkRepHash key off, ()) m

@[expose] def lkRepCacheInitSpec : Spec [i64] [] :=
  fun (c, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      (region c 408 ⋆ R) m ∧
      ∀ m',
        (lkRepCacheInlineMem c (List.replicate 16 ⟨0#64, 0#32, 0#32, 1#64⟩) 0 ⋆ R) m' →
        Q () m'

@[expose] def lkRepCacheLookupSpec : Spec [i64, i64, i32] [i64] :=
  fun (c, key, off, ()) m Q _ =>
    if key = 0#64 then
      Q (0#64, ()) m
    else
      ∃ (entriesPtr : BitVec 64) (mask len : BitVec 64) (slots : List LkRepEntryVal)
        (R : Mem 64 → Prop),
        mask.toNat + 1 = slots.length ∧
        slots.length < 2 ^ 64 ∧
        (cell64 (c + 384#64) entriesPtr ⋆
         cell64 (c + 392#64) mask ⋆
         cell64 (c + 400#64) len ⋆
         lkRepEntriesMem entriesPtr slots ⋆ R) m ∧
        Q (lkRepProbeLookup slots mask.toNat key off
            ((lkRepHash key off &&& mask).toNat) slots.length, ()) m

/-- `lk_expr_mk_bvar(rt, idx)` WP contract (handles non-scalar `idx` via `lk_dec`, rejects
`idx ≥ 0xFFFFF`, handles OOM, and constructs exact `LkCtor(0, 1, 8)` with cached `Expr.Data`). -/
@[expose] def lkExprMkBVarSpec : Spec [i64, i64] [i64] :=
  fun (rt, idx, ()) m Q _ =>
    if isTaggedScalar idx = false then
      lkDecCoreSpec (rt, idx, ()) m
        (fun _ m1 => Q (0#64, ()) m1)
        (fun _ _ _ _ => False)
    else
      let iv := (lkUnbox idx).toNat
      if lkExprMaxBvr ≤ iv then
        Q (0#64, ()) m
      else
        ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
          (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
          ∀ p m',
            ((p = 0#64 ∧
              MultiMayOom regs 24 ∧
              (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
             (∃ (regs' : List RegionEntry) (cap : Nat),
                SameRegionsGeom regs regs' ∧
                p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
                24 ≤ cap ∧ cap = allocCap 24 ∧ live p = none ∧
                (MultiHeapInv rt regs' (live.insert p cap) ⋆
                 lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
                 LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
                 cell64 (p + 8#64) idx ⋆
                 cell64 (p + 16#64) (LkExpr.bvar iv).data ⋆
                 region (p + 24#64) (cap - 24) ⋆ R) m')) →
            Q (p, ()) m'

/-- `lk_expr_mk_app(rt, fn, arg)` WP contract allowing shared `fn = arg` (`App(x, x)`) AND
covering BOTH OOM (`lk_dec(rt, fn); lk_dec(rt, arg); return 0`) AND success (`LkCtor(5, 2, 8)`
with `lkExprMkAppData` cached at `+24`, matching `(LkExpr.app f a).data`). -/
@[expose] def lkExprMkAppSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, fn, arg, ()) m Q _ =>
    ∃ (fHdr aHdr : LeanObjHdr) (fData aData : BitVec 64)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
      lkExprObjDataAt fn fHdr fData m ∧
      lkExprObjDataAt arg aHdr aData m ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
      (∀ m1, MultiMayOom regs 32 →
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 →
        lkDecCoreSpec (rt, fn, ()) m1
          (fun _ m2 =>
            lkDecCoreSpec (rt, arg, ()) m2
              (fun _ m3 => Q (0#64, ()) m3)
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) ∧
      (∀ p m',
        (∃ (regs' : List RegionEntry) (cap : Nat),
          SameRegionsGeom regs regs' ∧
          p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
          32 ≤ cap ∧ cap = allocCap 32 ∧ live p = none ∧
          (MultiHeapInv rt regs' (live.insert p cap) ⋆
           lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
           LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
           cell64 (p + 8#64) fn ⋆
           cell64 (p + 16#64) arg ⋆
           cell64 (p + 24#64) (lkExprMkAppData fData aData) ⋆
           region (p + 32#64) (cap - 32) ⋆ R) m') →
        Q (p, ()) m')

end

end LeanQbe.T.Examples.LeanKernel.Core.Spec
