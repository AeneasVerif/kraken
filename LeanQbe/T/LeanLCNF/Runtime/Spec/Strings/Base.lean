/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers.Base

/-!
# Shared Representation & Pure UTF-8/Decimal Definitions for `Strings` (`Runtime.Spec.Strings.Base`)

Canonical object predicates (`StrCanon`, `ListConsCanon`, `ExclListMem`, `IsListInHeap`,
`MpzCanon`, `NatInHeap`) and pure UTF-8, `Char`, string-position, heap-RC-update, and decimal
formatting models shared across the `19` per-function `Runtime.Spec.Strings.<c_fn>` leaves.

Zero `: Spec` definitions, zero `LcnfC0Strings` source imports, zero legacy `LcnfC0*Proof/Spec`
imports, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-! ## 1. Constants, Object Layouts, and Canonical Predicates -/

@[expose] public def strMaxCap : Nat := 268435415
@[expose] public def mpzMaxLimbsNat : Nat := 13421770
@[expose] public def listConsTag : Nat := 1

@[expose] public def strHeaderWord : BitVec 64 := 0xf901000000000001#64
@[expose] public def listConsHeaderWord : BitVec 64 := 0x0102001800000001#64
@[expose] public def mpzHeaderWord : BitVec 64 := 0xfa00000000000001#64

@[expose] public def strAllocBytes (cap : Nat) : Nat := align8 (32 + cap)
@[expose] public def sarrayAllocBytes (cap : Nat) : Nat := align8 (24 + cap)
@[expose] public def mpzAllocBytes (cap : Nat) : Nat := 16 + 8 * cap

@[expose] public def boxNat (n : Nat) : BitVec 64 := BitVec.ofNat 64 (2 * n + 1)

@[expose] public def strPayload (o : LcnfObj) : List UInt8 := o.scalarData.dropLast

@[expose] public def mkStrObj (addr : BitVec 64) (rc : BitVec 32) (cap : Nat)
    (payload : List UInt8) (strLen : Nat) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 0
    other := 1
    tag := stringTag
    cap := cap
    arrSize := payload.length + 1
    strLen := strLen
    scalarData := payload ++ [0] }

@[expose] public def mkMpzObj (addr : BitVec 64) (rc : BitVec 32)
    (limbs : List (BitVec 64)) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 0
    other := 0
    tag := mpzTag
    cap := limbs.length
    arrSize := limbs.length
    limbs := limbs }

@[expose] public def StrCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧
    o.addr.toNat % 8 = 0 ∧
      0 ≤ o.rc.toInt ∧
        o.csSz = 0 ∧
          o.other = 1 ∧
            o.tag = stringTag ∧
              1 ≤ o.arrSize ∧
                o.arrSize ≤ o.cap ∧
                  o.cap ≤ strMaxCap ∧
                    o.scalarData.length = o.arrSize ∧
                      o.scalarData.getLast? = some 0 ∧
                        o.strLen < 2 ^ 64

@[expose] public def strGrowCap (rc : BitVec 32) (oldCap need : Nat) : Nat :=
  if rc = 1#32 then min strMaxCap (max (oldCap * 2) need) else need

@[expose] public def mkListConsObj (addr : BitVec 64) (rc : BitVec 32)
    (hd tl : BitVec 64) : LcnfObj :=
  { addr := addr
    rc := rc
    csSz := 24
    other := 2
    tag := listConsTag
    fields := [hd, tl] }

@[expose] public def ListConsCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧
    o.addr.toNat % 8 = 0 ∧
      0 ≤ o.rc.toInt ∧
        o.csSz = 24 ∧
          o.other = 2 ∧
            o.tag = listConsTag ∧
              o.fields.length = 2 ∧
                o.scalarData = []

public inductive ExclListMem : BitVec 64 → List (BitVec 64) → List LcnfObj → Prop
  | nil : ExclListMem 1#64 [] []
  | cons {p hd tl : BitVec 64} {rest : List (BitVec 64)} {o : LcnfObj} {os : List LcnfObj} :
      o = mkListConsObj p 1#32 hd tl →
      p ≠ 0#64 →
      p.toNat % 8 = 0 →
      ExclListMem tl rest os →
      ExclListMem p (hd :: rest) (o :: os)

public inductive IsListInHeap (objs : List LcnfObj) : BitVec 64 → List (BitVec 64) → Prop
  | nil : IsListInHeap objs 1#64 []
  | cons {p hd tl : BitVec 64} {rest : List (BitVec 64)} {node : LcnfObj} :
      node ∈ objs →
      node.addr = p →
      ListConsCanon node →
      node.fields = [hd, tl] →
      (p &&& 1#64) = 0#64 →
      IsListInHeap objs tl rest →
      IsListInHeap objs p (hd :: rest)

@[expose] public def MpzCanon (o : LcnfObj) : Prop :=
  o.addr ≠ 0#64 ∧
    o.addr.toNat % 8 = 0 ∧
      0 ≤ o.rc.toInt ∧
        o.csSz < 65536 ∧
          o.other = 0 ∧
            o.tag = mpzTag ∧
              o.limbs.length = o.cap ∧
                o.arrSize ≤ o.cap ∧
                  o.cap ≤ 33554429

@[expose] public def mpzLimbsVal (xs : List (BitVec 64)) : Nat :=
  xs.foldr (fun w acc => w.toNat + 2 ^ 64 * acc) 0

@[expose] public def trimZeroLimbsLen : List (BitVec 64) → Nat → Nat
  | _, 0 => 0
  | xs, k + 1 => if xs.getD k 0#64 = 0#64 then trimZeroLimbsLen xs k else k + 1

@[expose] public def NatInHeap (n : BitVec 64) (val : Nat) (objs : List LcnfObj) : Prop :=
  if (n &&& 1#64) ≠ 0#64 then val = (n >>> 1).toNat
  else
    ∃ nObj, nObj ∈ objs ∧ nObj.addr = n ∧ MpzCanon nObj ∧
      val = mpzLimbsVal (nObj.limbs.take nObj.arrSize)

/-! ## 2. Pure Char, UTF-8, Comparison, Heap-Update, and Decimal Helpers -/

@[expose] public def isValidCharNat (v : Nat) : Bool :=
  v < 0xd800 || (0xe000 ≤ v && v < 0x110000)

@[expose] public def charOfNatVal (arg : BitVec 64) : BitVec 64 :=
  if (arg &&& 1#64) = 0#64 then 0#64
  else
    let v := (arg >>> 1).toNat
    if isValidCharNat v then BitVec.ofNat 64 v else 0#64

@[expose] public def utf8LenNat (cp : Nat) : Nat :=
  if cp ≤ 0x7f then 1
  else if cp ≤ 0x7ff then 2
  else if cp ≤ 0xffff then 3
  else 4

@[expose] public def utf8EncodeBytes (cp : Nat) : List UInt8 :=
  if cp ≤ 0x7f then
    [UInt8.ofNat cp]
  else if cp ≤ 0x7ff then
    [UInt8.ofNat (0xc0 ||| (cp >>> 6)), UInt8.ofNat (0x80 ||| (cp &&& 0x3f))]
  else if cp ≤ 0xffff then
    [ UInt8.ofNat (0xe0 ||| (cp >>> 12))
    , UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3f))
    , UInt8.ofNat (0x80 ||| (cp &&& 0x3f)) ]
  else
    [ UInt8.ofNat (0xf0 ||| ((cp >>> 18) &&& 0x07))
    , UInt8.ofNat (0x80 ||| ((cp >>> 12) &&& 0x3f))
    , UInt8.ofNat (0x80 ||| ((cp >>> 6) &&& 0x3f))
    , UInt8.ofNat (0x80 ||| (cp &&& 0x3f)) ]

@[expose] public def charOpVal (op arg : BitVec 64) : BitVec 64 :=
  if op = 0#64 then charOfNatVal arg
  else boxNat (utf8LenNat (arg &&& 0xffffffff#64).toNat)

@[expose] public def utf8DecodeStepAt (bs : List UInt8) (idx : Nat) : Nat :=
  if idx ≥ bs.length then 0
  else
    let b0 := bs[idx]!.toNat
    if (b0 &&& 0x80) = 0 then 1
    else if (b0 &&& 0xe0) = 0xc0 then if idx + 1 < bs.length then 2 else 1
    else if (b0 &&& 0xf0) = 0xe0 then if idx + 2 < bs.length then 3 else 1
    else if (b0 &&& 0xf8) = 0xf0 then if idx + 3 < bs.length then 4 else 1
    else 1

@[expose] public def utf8DecodeCpAt (bs : List UInt8) (idx : Nat) : BitVec 64 :=
  if idx ≥ bs.length then 65#64
  else
    let b0 := bs[idx]!.toNat
    if (b0 &&& 0x80) = 0 then BitVec.ofNat 64 b0
    else if (b0 &&& 0xe0) = 0xc0 then
      if idx + 1 < bs.length then
        let b1 := bs[idx + 1]!.toNat
        BitVec.ofNat 64 (((b0 &&& 0x1f) <<< 6) ||| (b1 &&& 0x3f))
      else 65#64
    else if (b0 &&& 0xf0) = 0xe0 then
      if idx + 2 < bs.length then
        let b1 := bs[idx + 1]!.toNat
        let b2 := bs[idx + 2]!.toNat
        BitVec.ofNat 64 (((b0 &&& 0x0f) <<< 12) ||| ((b1 &&& 0x3f) <<< 6) ||| (b2 &&& 0x3f))
      else 65#64
    else if (b0 &&& 0xf8) = 0xf0 then
      if idx + 3 < bs.length then
        let b1 := bs[idx + 1]!.toNat
        let b2 := bs[idx + 2]!.toNat
        let b3 := bs[idx + 3]!.toNat
        BitVec.ofNat 64
          (((b0 &&& 0x07) <<< 18) ||| ((b1 &&& 0x3f) <<< 12) |||
            ((b2 &&& 0x3f) <<< 6) ||| (b3 &&& 0x3f))
      else 65#64
    else 65#64

public theorem utf8DecodeStepAt_pos {bs : List UInt8} {idx : Nat} (h : idx < bs.length) :
    1 ≤ utf8DecodeStepAt bs idx ∧ idx + utf8DecodeStepAt bs idx ≤ bs.length := by
  unfold utf8DecodeStepAt
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  dsimp only
  split
  · omega
  · split
    · split <;> omega
    · split
      · split <;> omega
      · split
        · split <;> omega
        · omega

@[expose] public def utf8DecodeFrom (bs : List UInt8) (idx : Nat) : List (BitVec 64) :=
  if h : idx < bs.length then
    let _ := h
    ((utf8DecodeCpAt bs idx <<< 1) ||| 1#64) ::
      utf8DecodeFrom bs (idx + utf8DecodeStepAt bs idx)
  else []
termination_by bs.length - idx
decreasing_by
  have := (utf8DecodeStepAt_pos h).1
  omega

@[expose] public def utf8CountFrom (bs : List UInt8) (idx : Nat) : Nat :=
  (utf8DecodeFrom bs idx).length

@[expose] public def utf8EncodeList : List (BitVec 64) → List UInt8
  | [] => []
  | hd :: tl => utf8EncodeBytes ((hd >>> 1) &&& 0xffffffff#64).toNat ++ utf8EncodeList tl

@[expose] public def strCmpOpVal (op : BitVec 64) (bs1 bs2 : List UInt8) : BitVec 64 :=
  if op = 0#64 then if cmpByteSlices bs1 bs2 = 1#64 then 1#64 else 0#64
  else if op = 1#64 then if cmpByteSlices bs1 bs2 = 0#64 then 1#64 else 0#64
  else cmpByteSlices bs1 bs2

@[expose] public def strPosClamp (v : BitVec 64) (sz : Nat) : Nat :=
  if (v &&& 1#64) ≠ 0#64 then min (v >>> 1).toNat sz else sz

@[expose] public def isUtf8ContByte (b : UInt8) : Bool :=
  (b.toNat &&& 0xc0) = 0x80

@[expose] public def strPosExtractRange (bs : List UInt8) (idxV endV : BitVec 64) : Nat × Nat :=
  let sz := bs.length
  let b0 := strPosClamp idxV sz
  let e0 := strPosClamp endV sz
  if b0 < e0 then
    if isUtf8ContByte bs[b0]! then (sz, e0)
    else if e0 < sz ∧ isUtf8ContByte bs[e0]! then (b0, sz)
    else (b0, e0)
  else (b0, e0)

@[expose] public def mpzLimbsSucc : List (BitVec 64) → List (BitVec 64)
  | [] => [1#64]
  | l :: ls =>
    if l = 0xffffffffffffffff#64 then 0#64 :: mpzLimbsSucc ls
    else (l + 1#64) :: ls

@[expose] public def strPosOpVal (op : BitVec 64) (bs : List UInt8)
    (idxV _endV : BitVec 64) : BitVec 64 :=
  let sz := bs.length
  if op = 0#64 then
    if (idxV &&& 1#64) = 0#64 then 65#64
    else let idx := (idxV >>> 1).toNat; if idx < sz then utf8DecodeCpAt bs idx else 65#64
  else if op = 1#64 then
    if (idxV &&& 1#64) = 0#64 then idxV
    else
      let idx := (idxV >>> 1).toNat
      if idx < sz then ((BitVec.ofNat 64 (idx + utf8DecodeStepAt bs idx)) <<< 1) ||| 1#64
      else ((BitVec.ofNat 64 (idx + 1)) <<< 1) ||| 1#64
  else if op = 2#64 then
    if (idxV &&& 1#64) = 0#64 then 1#64
    else if (idxV >>> 1).toNat < sz then 0#64 else 1#64
  else if op = 4#64 then
    if (idxV &&& 1#64) = 0#64 then 0#64
    else let idx := (idxV >>> 1).toNat
      if h : idx < sz then BitVec.setWidth 64 bs[idx].toBitVec else 0#64
  else
    if (idxV &&& 1#64) = 0#64 then 0#64
    else let idx := (idxV >>> 1).toNat
      if idx > sz then 0#64
      else if h : idx < sz then
        if (bs[idx].toNat &&& 0xc0) ≠ 0x80 then 1#64 else 0#64
      else 1#64

@[expose] public def natDigitsRev (n : Nat) : List UInt8 :=
  if _h : n = 0 then []
  else UInt8.ofNat (48 + n % 10) :: natDigitsRev (n / 10)
termination_by n
decreasing_by omega

@[expose] public def natToDecimalBytes (n : Nat) : List UInt8 :=
  if n = 0 then [UInt8.ofNat 48] else (natDigitsRev n).reverse

@[expose] public def incObjList (v : BitVec 64) (objs : List LcnfObj) : List LcnfObj :=
  if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then objs
  else objs.map (fun o => if o.addr = v then o.withRc (incRcVal o.rc) else o)

@[expose] public def incElemsList : List (BitVec 64) → List LcnfObj → List LcnfObj
  | [], objs => objs
  | v :: vs, objs => incElemsList vs (incObjList v objs)

@[expose] public def addRcObjList (v : BitVec 64) (delta : Nat) (objs : List LcnfObj) :
    List LcnfObj :=
  objs.map (fun o =>
    if o.addr = v ∧ o.rc ≠ 0#32 then o.withRc (o.rc + BitVec.ofNat 32 delta) else o)

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
