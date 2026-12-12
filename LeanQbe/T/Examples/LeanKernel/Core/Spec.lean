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
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Replace
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Abstract

public section

/-! ## 0. Upstream `lean.h` (v4.37.0) Runtime Constants & Two-Zone `H_heap ∪ H_persist` Model -/

@[expose] def lkMaxCtorTag : Nat := 243
@[expose] def lkTagClosure : Nat := 245
@[expose] def lkTagArray : Nat := 246
@[expose] def lkTagSArray : Nat := 248
@[expose] def lkTagString : Nat := 249
@[expose] def lkTagMpz : Nat := 250
@[expose] def lkTagThunk : Nat := 251
@[expose] def lkTagTask : Nat := 252
@[expose] def lkTagRef : Nat := 253
@[expose] def lkTagExternal : Nat := 254
@[expose] def lkTagPromise : Nat := 244
@[expose] def lkMaxCtorNumObjs : Nat := 255
@[expose] def lkMaxCtorScalarsSize : Nat := 1023
@[expose] def lkMaxSmallNat : Nat := 2 ^ 63 - 1
@[expose] def lkRcStuckSt : BitVec 32 := 0x80010000#32
@[expose] def lkRcSticky : BitVec 32 := 0x90000000#32
@[expose] def lkRcStickyDrop : BitVec 32 := 0xA0000000#32
@[expose] def lkRcLastMt : BitVec 32 := 0xFFFFFFFF#32
@[expose] def lkRcIsLastRef (rc : BitVec 32) : Bool := rc == 1#32 || rc == lkRcLastMt

@[expose] def lkBox (n : BitVec 64) : BitVec 64 := (n <<< 1) ||| 1#64
@[expose] def lkUnbox (o : BitVec 64) : BitVec 64 := o >>> 1
@[expose] def lkAlign8 (n : Nat) : Nat := ((n + 7) / 8) * 8
@[expose] def lkCtorRawSize (numObjs scalarSz : Nat) : Nat := 8 + numObjs * 8 + scalarSz
@[expose] def lkCtorAlignedSize (numObjs scalarSz : Nat) : Nat :=
  lkAlign8 (lkCtorRawSize numObjs scalarSz)

@[expose] def lkMkCtorHdr (tag numObjs scalarSz : Nat) : LeanObjHdr :=
  let aligned := lkCtorAlignedSize numObjs scalarSz
  { rc := 1#32
    csSz := BitVec.ofNat 16 (if aligned < 65536 then aligned else 0)
    other := BitVec.ofNat 8 numObjs
    tag := BitVec.ofNat 8 tag }

@[expose] def lkIncRcN (h : LeanObjHdr) (n : Nat) : LeanObjHdr :=
  if n = 0 ∨ h.rc = 0#32 then h
  else if h.rc.toNat < 2 ^ 31 then
    if h.rc.toNat + n < 2 ^ 31 then { h with rc := BitVec.ofNat 32 (h.rc.toNat + n) }
    else { h with rc := lkRcStuckSt }
  else if h.rc.toNat ≤ lkRcSticky.toNat then h
  else if n < h.rc.toNat - lkRcSticky.toNat then
    { h with rc := BitVec.ofNat 32 (h.rc.toNat - n) }
  else { h with rc := lkRcSticky }

@[expose] def lkDecRc1 (h : LeanObjHdr) : LeanObjHdr :=
  if 1 < h.rc.toNat ∧ h.rc.toNat < 2 ^ 31 then { h with rc := h.rc - 1#32 }
  else if lkRcStickyDrop.toNat < h.rc.toNat ∧ h.rc.toNat < 0xFFFFFFFF then
    { h with rc := h.rc + 1#32 }
  else h

structure LkRtMeta where
  delStack     : BitVec 64
  delLen       : Nat
  delCap       : Nat
  liveObjs     : Nat
  liveMpzLimbs : Nat
  oomDrops     : Nat
  deriving DecidableEq, Repr

@[expose] def lkRtMetaMem (rt : BitVec 64) (rm : LkRtMeta) : Mem 64 → Prop :=
  cell64 (rt + 1552#64) rm.delStack ⋆
  cell64 (rt + 1560#64) (BitVec.ofNat 64 rm.delLen) ⋆
  cell64 (rt + 1568#64) (BitVec.ofNat 64 rm.delCap) ⋆
  cell64 (rt + 1576#64) (BitVec.ofNat 64 rm.liveObjs) ⋆
  cell64 (rt + 1584#64) (BitVec.ofNat 64 rm.liveMpzLimbs) ⋆
  cell64 (rt + 1592#64) (BitVec.ofNat 64 rm.oomDrops)

inductive LkObjPayload where
  | ctor (objs : List (BitVec 64)) (scalars : List UInt8)
  | closure (funPtr : BitVec 64) (arity numFixed : BitVec 16) (pad : BitVec 32)
      (objs : List (BitVec 64))
  | array (cap : Nat) (elems : List (BitVec 64))
  | sarray (size cap : Nat) (data : List UInt8)
  | string (size cap utf8Len : Nat) (data : List UInt8)
  | mpz (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64) (limbs : List (BitVec 64)) (limbCap : Nat)
  | thunk (val cls : BitVec 64)
  | task (val imp : BitVec 64)
  | ref (val : BitVec 64)
  | external (cls data : BitVec 64)
  | promise (res : BitVec 64)
  deriving DecidableEq, Repr

@[expose] def LkObjPayload.mpzBuf? : LkObjPayload → Option (BitVec 64 × Nat)
  | .mpz _ _ mpD _ limbCap => if mpD = 0#64 then none else some (mpD, limbCap)
  | _ => none

@[expose] def LkObjPayload.atPtr (p : BitVec 64) (cap : Nat) : LkObjPayload → Mem 64 → Prop
  | .ctor objs scalars =>
    let objBytes := objs.length * 8
    let endOff := 8 + objBytes + scalars.length
    array64 (p + 8#64) objs ⋆ bytes (p + BitVec.ofNat 64 (8 + objBytes)) scalars ⋆
      region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .closure funPtr arity numFixed pad objs =>
    let endOff := 24 + objs.length * 8
    cell64 (p + 8#64) funPtr ⋆ cell (t := i16) (p + 16#64) arity ⋆
      cell (t := i16) (p + 18#64) numFixed ⋆ cell (t := i32) (p + 20#64) pad ⋆
      array64 (p + 24#64) objs ⋆ region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .array arrCap elems =>
    let usedEnd := 24 + elems.length * 8
    cell64 (p + 8#64) (BitVec.ofNat 64 elems.length) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      array64 (p + 24#64) elems ⋆ region (p + BitVec.ofNat 64 usedEnd) (cap - usedEnd)
  | .sarray sz arrCap data =>
    let endOff := 24 + data.length
    cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      bytes (p + 24#64) data ⋆ region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .string sz arrCap utf8Len data =>
    let endOff := 32 + data.length
    cell64 (p + 8#64) (BitVec.ofNat 64 sz) ⋆ cell64 (p + 16#64) (BitVec.ofNat 64 arrCap) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 utf8Len) ⋆ bytes (p + 32#64) data ⋆
      region (p + BitVec.ofNat 64 endOff) (cap - endOff)
  | .mpz mpAlloc mpSize mpD limbs limbCap =>
    cell (t := i32) (p + 8#64) mpAlloc ⋆ cell (t := i32) (p + 12#64) mpSize ⋆
      cell64 (p + 16#64) mpD ⋆ region (p + 24#64) (cap - 24) ⋆
      (if mpD = 0#64 then emp
       else array64 mpD limbs ⋆
            region (mpD + BitVec.ofNat 64 (limbs.length * 8)) (limbCap - limbs.length * 8))
  | .thunk val cls =>
    cell64 (p + 8#64) val ⋆ cell64 (p + 16#64) cls ⋆ region (p + 24#64) (cap - 24)
  | .task val imp =>
    cell64 (p + 8#64) val ⋆ cell64 (p + 16#64) imp ⋆ region (p + 24#64) (cap - 24)
  | .ref val => cell64 (p + 8#64) val ⋆ region (p + 16#64) (cap - 16)
  | .external cls data =>
    cell64 (p + 8#64) cls ⋆ cell64 (p + 16#64) data ⋆ region (p + 24#64) (cap - 24)
  | .promise res => cell64 (p + 8#64) res ⋆ region (p + 16#64) (cap - 16)

@[expose] def LkObjPayload.Wf (hdr : LeanObjHdr) (cap : Nat) : LkObjPayload → Prop
  | .ctor objs scalars =>
    hdr.tag.toNat ≤ lkMaxCtorTag ∧ hdr.other.toNat = objs.length ∧
      objs.length ≤ lkMaxCtorNumObjs ∧ 8 + objs.length * 8 + scalars.length ≤ cap ∧ cap ≤ 2 ^ 64
  | .closure _ arity numFixed _ objs =>
    hdr.tag.toNat = lkTagClosure ∧ numFixed.toNat = objs.length ∧ numFixed.toNat < arity.toNat ∧
      24 + objs.length * 8 ≤ cap ∧ cap ≤ 2 ^ 64
  | .array arrCap elems =>
    hdr.tag.toNat = lkTagArray ∧ elems.length ≤ arrCap ∧ 24 + arrCap * 8 ≤ cap ∧ cap ≤ 2 ^ 64
  | .sarray sz arrCap data =>
    hdr.tag.toNat = lkTagSArray ∧ sz ≤ arrCap ∧ 24 + data.length ≤ cap ∧ cap ≤ 2 ^ 64
  | .string sz arrCap _ data =>
    hdr.tag.toNat = lkTagString ∧ 0 < sz ∧ sz ≤ arrCap ∧ data.length = sz ∧
      32 + arrCap ≤ cap ∧ cap ≤ 2 ^ 64
  | .mpz mpAlloc mpSize mpD limbs limbCap =>
    hdr.tag.toNat = lkTagMpz ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64 ∧
      (mpD = 0#64 → limbs = [] ∧ limbCap = 0) ∧
      (mpD ≠ 0#64 → mpSize.toInt.natAbs = limbs.length ∧ limbs.length ≤ mpAlloc.toNat ∧
        limbs.length * 8 ≤ limbCap ∧ limbCap ≤ 2 ^ 64)
  | .thunk _ _ => hdr.tag.toNat = lkTagThunk ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64
  | .task _ _ => hdr.tag.toNat = lkTagTask ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64
  | .ref _ => hdr.tag.toNat = lkTagRef ∧ 16 ≤ cap ∧ cap ≤ 2 ^ 64
  | .external _ _ => hdr.tag.toNat = lkTagExternal ∧ 24 ≤ cap ∧ cap ≤ 2 ^ 64
  | .promise _ => hdr.tag.toNat = lkTagPromise ∧ 16 ≤ cap ∧ cap ≤ 2 ^ 64

structure LkHeapObj where
  hdr : LeanObjHdr
  cap : Nat
  pay : LkObjPayload
  deriving DecidableEq, Repr

@[expose] def LkHeapObj.atPtr (p : BitVec 64) (o : LkHeapObj) : Mem 64 → Prop :=
  LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ o.pay.atPtr p o.cap

structure LkPersistObj where
  hdr      : LeanObjHdr
  payBytes : List UInt8
  mpzLimbs : Option (BitVec 64 × List (BitVec 64)) := none
  deriving DecidableEq, Repr

@[expose] def LkPersistObj.atPtr (p : BitVec 64) (o : LkPersistObj) : Mem 64 → Prop :=
  LeanObjHdr.bytesRep.atPtr p o.hdr ⋆ bytes (p + 8#64) o.payBytes ⋆
    match o.mpzLimbs with
    | none => emp
    | some (mpD, limbs) => array64 mpD limbs

abbrev LkHeapMap : Type := BitVec 64 → Option LkHeapObj
abbrev LkPersistMap : Type := BitVec 64 → Option LkPersistObj

@[expose] def LkHeapMap.empty : LkHeapMap := fun _ => none
@[expose] def LkPersistMap.empty : LkPersistMap := fun _ => none

@[expose] def lkHeapObjsMem (H : LkHeapMap) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps =>
    (match H p with | some o => o.atPtr p | none => fun _ => False) ⋆ lkHeapObjsMem H ps

@[expose] def lkPersistObjsMem (P : LkPersistMap) : List (BitVec 64) → Mem 64 → Prop
  | [] => emp
  | p :: ps =>
    (match P p with | some o => o.atPtr p | none => fun _ => False) ⋆ lkPersistObjsMem P ps

@[expose] def LkPersistMem (H_persist : LkPersistMap) : Mem 64 → Prop :=
  fun m =>
    ∃ pAddrs : List (BitVec 64),
      pAddrs.Nodup ∧
      (∀ p, (∃ o, H_persist p = some o) ↔ p ∈ pAddrs) ∧
      (∀ p o, H_persist p = some o → p ≠ 0#64 ∧ isTaggedScalar p = false ∧ o.hdr.rc = 0#32) ∧
      lkPersistObjsMem H_persist pAddrs m

@[expose] def LkHeapZoneInv (rt : BitVec 64) (H_heap : LkHeapMap)
    (Q : List (BitVec 64) := []) (H_queued : LkHeapMap := LkHeapMap.empty) : Mem 64 → Prop :=
  fun m =>
    ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta)
      (addrs : List (BitVec 64)) (dsRest : List (BitVec 64)) (dsCapBytes : Nat),
      addrs.Nodup ∧ Q.Nodup ∧
      (∀ p, H_heap p = none ∨ H_queued p = none) ∧
      (∀ p, (∃ o, H_heap p = some o) ↔ p ∈ addrs) ∧
      (∀ p, (∃ o, H_queued p = some o) ↔ p ∈ Q) ∧
      rm.delLen = Q.length ∧ rm.delLen ≤ rm.delCap ∧ rm.liveObjs = addrs.length + Q.length ∧
      (rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0) ∧
      (0 < rm.delCap →
        rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
        rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ Q.length + dsRest.length = rm.delCap) ∧
      (∀ p o, (H_heap p = some o ∨ H_queued p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
        o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
      (∀ p, (∃ c, live p = some c) ↔
        (p ∈ addrs ∨ p ∈ Q ∨ (0 < rm.delCap ∧ p = rm.delStack) ∨
         ∃ q o lcap, (H_heap q = some o ∨ H_queued q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap))) ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
       (if rm.delCap = 0 then emp
        else array64 rm.delStack (Q ++ dsRest) ⋆
             region (rm.delStack + BitVec.ofNat 64 (rm.delCap * 8))
               (dsCapBytes - rm.delCap * 8)) ⋆
       lkHeapObjsMem H_heap addrs ⋆ lkHeapObjsMem H_queued Q) m

/-- Two-zone separation-logic invariant `H = H_heap ∪ H_persist` (matching `LK-2a` runtime). -/
@[expose] def LkTwoZoneInv (rt : BitVec 64) (H_heap : LkHeapMap)
    (H_persist : LkPersistMap) : Mem 64 → Prop :=
  fun m =>
    (∀ p, H_heap p = none ∨ H_persist p = none) ∧
    (LkHeapZoneInv rt H_heap [] LkHeapMap.empty ⋆ LkPersistMem H_persist) m

@[expose] def LkNatDenotes (H : LkHeapMap) (o : BitVec 64) (n : Nat) : Prop :=
  (n ≤ lkMaxSmallNat ∧ o = lkBox (BitVec.ofNat 64 n)) ∨
  (lkMaxSmallNat < n ∧
    ∃ (e : LkHeapObj) (mpAlloc mpSize : BitVec 32) (mpD : BitVec 64)
      (limbs : List (BitVec 64)) (limbCap : Nat),
      H o = some e ∧ e.hdr.tag.toNat = lkTagMpz ∧
      e.pay = .mpz mpAlloc mpSize mpD limbs limbCap ∧ mpD ≠ 0#64 ∧
      mpSize.toNat = limbs.length ∧ 0 < limbs.length ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧ limbsVal limbs = n)

/-! ### Core `LeanObj` Runtime WP Contracts (Matching `LK-2a`) -/

@[expose] def lkBoxSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ => Q (lkBox n, ()) m

@[expose] def lkUnboxSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ => Q (lkUnbox o, ()) m

@[expose] def lkIsScalarSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ => Q (if isTaggedScalar o then 1#32 else 0#32, ()) m

@[expose] def lkObjTagSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if isTaggedScalar o then Q ((lkUnbox o).setWidth 32, ()) m
    else ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧ Q (hdr.tag.setWidth 32, ()) m

@[expose] def lkIsExclusiveSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then Q (0#32, ()) m
    else ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧ Q (if hdr.rc == 1#32 then 1#32 else 0#32, ()) m

@[expose] def lkIncNSpec : Spec [i64, i64] [] :=
  fun (o, n, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true ∨ n = 0#64 then Q () m
    else ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN hdr n.toNat) ⋆ R) m' → Q () m'

@[expose] def lkIncSpec : Spec [i64] [] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then Q () m
    else ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
      ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkIncRcN hdr 1) ⋆ R) m' → Q () m'

@[expose] def lkAllocCtorSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (rt, tag, numObjs, scalarSz, ()) m Q _ =>
    if lkMaxCtorTag < tag.toNat ∨ lkMaxCtorNumObjs < numObjs.toNat ∨
       lkMaxCtorScalarsSize < scalarSz.toNat then Q (0#64, ()) m
    else
      let aligned := lkCtorAlignedSize numObjs.toNat scalarSz.toNat
      ∃ (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (R : Mem 64 → Prop),
        (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m ∧
        ∀ p m',
          ((p = 0#64 ∧ MultiMayOom regs aligned ∧
            (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m') ∨
           (∃ (regs' : List RegionEntry) (cap : Nat),
              SameRegionsGeom regs regs' ∧
              p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ isTaggedScalar p = false ∧
              aligned ≤ cap ∧ cap = allocCap aligned ∧
              16 ≤ cap ∧ cap % 16 = 0 ∧ p.toNat + cap < 2 ^ 64 ∧ live p = none ∧
              (MultiHeapInv rt regs' (live.insert p cap) ⋆
               lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
               LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag.toNat numObjs.toNat scalarSz.toNat) ⋆
               array64 (p + 8#64) (List.replicate numObjs.toNat 1#64) ⋆
               region (p + BitVec.ofNat 64 (8 + numObjs.toNat * 8))
                 (cap - (8 + numObjs.toNat * 8)) ⋆ R) m')) →
          Q (p, ()) m'

@[expose] def lkCtorGetSpec : Spec [i64, i32] [i64] :=
  fun (o, i, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkCtorSetSpec : Spec [i64, i32, i64] [] :=
  fun (o, i, v, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) old ⋆ R) m ∧
      ∀ m', (cell64 (o + 8#64 + (i.setWidth 64 <<< 3)) v ⋆ R) m' → Q () m'

@[expose] def lkCtorGetU8Spec : Spec [i64, i32] [i32] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v.setWidth 32, ()) m

@[expose] def lkCtorSetU8Spec : Spec [i64, i32, i32] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell (t := i8) (o + 8#64 + off.setWidth 64) (v.setWidth 8) ⋆ R) m' → Q () m'

@[expose] def lkCtorGetU64Spec : Spec [i64, i32] [i64] :=
  fun (o, off, ()) m Q _ =>
    ∃ (v : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + off.setWidth 64) v ⋆ R) m ∧ Q (v, ()) m

@[expose] def lkCtorSetU64Spec : Spec [i64, i32, i64] [] :=
  fun (o, off, v, ()) m Q _ =>
    ∃ (old : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64 + off.setWidth 64) old ⋆ R) m ∧
      ∀ m', (cell64 (o + 8#64 + off.setWidth 64) v ⋆ R) m' → Q () m'

@[expose] def lkDecNonFreeSpec : Spec [i64, i64] [i32] :=
  fun (_rt, o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
        lkRcIsLastRef hdr.rc = false ∧
        (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧
        ∀ m', (LeanObjHdr.bytesRep.atPtr o (lkDecRc1 hdr) ⋆ R) m' → Q (0#32, ()) m'

@[expose] def lkStringSizeSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (sz : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64) sz ⋆ R) m ∧ Q (sz, ()) m

@[expose] def lkStringByteAtSpec : Spec [i64, i64] [i32] :=
  fun (o, i, ()) m Q _ =>
    ∃ (b : BitVec 8) (R : Mem 64 → Prop),
      (cell (t := i8) (o + 32#64 + i) b ⋆ R) m ∧ Q (b.setWidth 32, ()) m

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
  match nblocks with
  | 0 => h
  | n + 1 =>
    let m : BitVec 64 := 0xc6a4a7935bd1e995#64
    let k0 := lkHashStrBlock bs (i * 8)
    let k1 := k0 * m
    let k2 := k1 ^^^ (k1 >>> 47)
    let k3 := k2 * m
    let h' := (h ^^^ k3) * m
    lkHashStrBlocks bs (i + 1) n h'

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

@[expose] def lkNatHash (n : Nat) : BitVec 64 := BitVec.ofNat 64 n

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
  else if u == .zero then v
  else if u == v then u
  else .imax u v

/-- Add `k` nested `.succ` constructors onto `u`. -/
@[expose] def LkLevel.addOffset : LkLevel → Nat → LkLevel
  | u, 0 => u
  | u, k + 1 => (LkLevel.addOffset u k).succ

/-- Structural total order on `LkName` for canonical `LkLevel.normalize` sorting. -/
@[expose] def lkNameLexLt : LkName → LkName → Bool
  | .anonymous, .anonymous => false
  | .anonymous, _ => true
  | _, .anonymous => false
  | .str p1 s1, .str p2 s2 =>
    if p1 == p2 then s1 < s2 else lkNameLexLt p1 p2
  | .str _ _, .num _ _ => true
  | .num _ _, .str _ _ => false
  | .num p1 n1, .num p2 n2 =>
    if p1 == p2 then n1 < n2 else lkNameLexLt p1 p2

/-- Order-comparison on normalized level bases matching upstream `Lean.Level.normLtAux`. -/
@[expose] def lkLevelNormLtCore : LkLevel → LkLevel → Bool
  | .zero, .zero => false
  | .zero, _ => true
  | _, .zero => false
  | .param a, .param b => a.hash.toNat < b.hash.toNat || (a.hash == b.hash && lkNameLexLt a b)
  | .param _, _ => true
  | _, .param _ => false
  | .mvar a, .mvar b => a.hash.toNat < b.hash.toNat || (a.hash == b.hash && lkNameLexLt a b)
  | .mvar _, _ => true
  | _, .mvar _ => false
  | .imax a1 a2, .imax b1 b2 =>
    if a1 == b1 then lkLevelNormLtCore a2 b2 else lkLevelNormLtCore a1 b1
  | .imax _ _, _ => true
  | _, .imax _ _ => false
  | .max a1 a2, .max b1 b2 =>
    if a1 == b1 then lkLevelNormLtCore a2 b2 else lkLevelNormLtCore a1 b1
  | .max _ _, _ => true
  | _, .max _ _ => false
  | .succ a, .succ b => lkLevelNormLtCore a b

@[expose] def lkLevelNormLt (u v : LkLevel) : Bool :=
  let bu := u.getLevelOffset
  let bv := v.getLevelOffset
  if bu == bv then u.getOffset < v.getOffset else lkLevelNormLtCore bu bv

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

@[expose] def lkMkNaryMax : List LkLevel → LkLevel
  | [] => .zero
  | [x] => x
  | x :: rest => .max x (lkMkNaryMax rest)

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

private theorem lkLevel_getLevelOffset_sizeOf_le (t : LkLevel) :
    sizeOf t.getLevelOffset ≤ sizeOf t := by
  induction t with
  | succ x ih => simp [LkLevel.getLevelOffset]; omega
  | _ => simp [LkLevel.getLevelOffset]

/-- Pure universe-level normalizer matching upstream `Lean.Level.normalize` (`Lean/Level.lean:381`)
and `Core/Level.lean:lk_level_normalize` (distributes `.succ` over `.max`, rewrites `isNeverZero`
`.imax` to `.max`, flattens/sorts/deduplicates `.max` arguments, and drops subsumed constants). -/
@[expose] def LkLevel.normalize (u : LkLevel) : LkLevel :=
  let k := u.getOffset
  match _h : u.getLevelOffset with
  | .max l1 l2 =>
    lkFinishMax (lkFlattenMax l1.normalize ++ lkFlattenMax l2.normalize) k
  | .imax l1 l2 =>
    if l2.isNeverZero then
      lkFinishMax (lkFlattenMax l1.normalize ++ lkFlattenMax l2.normalize) k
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

@[expose] def lkLookupParam : List LkName → List LkLevel → LkName → Option LkLevel
  | p :: ps, u :: us, target => if p == target then some u else lkLookupParam ps us target
  | _, _, _ => none

@[expose] def LkLevel.substParams (u : LkLevel) (ps : List LkName) (vs : List LkLevel) : LkLevel :=
  if !u.structHasParam then u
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
    lkExprMkData ((lkMixHash 7#64 (lkNatHash i)).setWidth 32) (i + 1) 0 false false false false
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
    let pfxH := (lkMixHash 23#64 (lkMixHash s.hash (lkNatHash i))).setWidth 32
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
      ∃ (mpSize : BitVec 32) (mpD : BitVec 64) (R : Mem 64 → Prop),
        if mpSize = 0#32 then
          (cell (t := i32) (o + 12#64) mpSize ⋆ R) m ∧ Q (0#64, ()) m
        else
          ∃ (l0 : BitVec 64),
            (cell (t := i32) (o + 12#64) mpSize ⋆ cell64 (o + 16#64) mpD ⋆ cell64 mpD l0 ⋆ R) m ∧
            Q (l0, ()) m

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

@[expose] def lkIsLikelyUnsharedSpec : Spec [i64] [i32] :=
  lkIsExclusiveSpec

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
      lkDecNonFreeSpec (rt, idx, ()) m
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
        lkDecNonFreeSpec (rt, fn, ()) m1
          (fun _ m2 =>
            lkDecNonFreeSpec (rt, arg, ()) m2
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
