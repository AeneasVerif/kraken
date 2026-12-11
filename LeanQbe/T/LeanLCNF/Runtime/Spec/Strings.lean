/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
public import LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Hub for `Strings` (`Runtime.Spec.Strings`)

Re-exports all `19` per-function R2b `Strings` contracts and defines `specs` (`noExit = false`),
`specs_nodup`, `specs_noExit_false`, `mem_*`, name-keyed `has_*` over `Γ.Sat specs` (via
`Env.Sat.has_of_noExit_false`), plus the `10` R0/R2 extern rows (`externSpecs`, `allSpecs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF.Runtime.Spec.Strings

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers

/-! ### `Base` -/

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

/-! ### `r2b_alloc_mpz` -/

@[expose] public def r2bAllocMpzSpec : Spec [i64, i64, i64] [i64] := fun (rt, cap, sz, ()) m Q X =>
  if sz.toNat ≤ cap.toNat ∧ cap.toNat ≤ 33554429 then
    let bytes := mpzAllocBytes cap.toNat
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st →
        st'.rem ≤ st.rem → st.rem - bytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p mpzHeaderWord ⋆
          cell64 (p + 8#64) (cap ||| (sz <<< 32)) ⋆
          region (p + 16#64) (8 * cap.toNat) ⋆ R) m' →
        Q (p, ()) m'
  else
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

/-! ### `r2b_str_alloc_cap` -/

@[expose] public def r2bStrAllocCapSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, cap, sz, len, ()) m Q X =>
    if sz.toNat < strMaxCap ∧ sz.toNat < cap.toNat ∧ cap.toNat ≤ strMaxCap then
      let reqBytes := strAllocBytes cap.toNat
      ∃ (st : RtC0State) (R : Mem 64 → Prop),
        (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        (rtC0Inv rt st ⋆ R) m ∧
        ∀ p st' m',
          p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st →
          st'.rem ≤ st.rem → st.rem - reqBytes ≤ st'.rem →
          (rtC0Inv rt st' ⋆ cell64 p strHeaderWord ⋆
            cell64 (p + 8#64) (sz + 1#64) ⋆ cell64 (p + 16#64) cap ⋆
            cell64 (p + 24#64) len ⋆ region (p + 32#64) sz.toNat ⋆
            bytes (p + 32#64 + sz) [(0 : UInt8)] ⋆
            region (p + 32#64 + sz + 1#64) (reqBytes - (32 + sz.toNat + 1)) ⋆ R) m' →
          Q (p, ()) m'
    else
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m

/-! ### `r2b_utf8_len` -/

@[expose] public def r2bUtf8LenSpec : Spec [i64] [i64] := fun (cp, ()) m Q _ =>
  Q (BitVec.ofNat 64 (utf8LenNat cp.toNat), ()) m

public theorem r2bUtf8LenSpec_xfree : Spec.XFree r2bUtf8LenSpec := by xfree

/-! ### `r2b_utf8_write` -/

@[expose] public def r2bUtf8WriteSpec : Spec [i64, i64] [i64] := fun (dst, cp, ()) m Q _ =>
  let bs := utf8EncodeBytes cp.toNat
  ∃ (remCap : Nat) (R : Mem 64 → Prop),
    bs.length ≤ remCap ∧ remCap ≤ 2 ^ 64 ∧
    (region dst remCap ⋆ R) m ∧
    ∀ m', (bytes dst bs ⋆ region (dst + BitVec.ofNat 64 bs.length) (remCap - bs.length) ⋆ R) m' →
      Q (BitVec.ofNat 64 bs.length, ()) m'

public theorem r2bUtf8WriteSpec_xfree : Spec.XFree r2bUtf8WriteSpec := by xfree

/-! ### `r2b_utf8_decode_step` -/

@[expose] public def r2bUtf8DecodeStepSpec : Spec [i64, i64, i64] [i64] :=
  fun (data, sz, idx, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    bs.length = sz.toNat ∧ (bytes data bs ⋆ R) m ∧
    Q (BitVec.ofNat 64 (utf8DecodeStepAt bs idx.toNat), ()) m

public theorem r2bUtf8DecodeStepSpec_xfree : Spec.XFree r2bUtf8DecodeStepSpec := by xfree

/-! ### `r2b_utf8_decode_cp` -/

@[expose] public def r2bUtf8DecodeCpSpec : Spec [i64, i64, i64] [i64] :=
  fun (data, sz, idx, ()) m Q _ =>
  ∃ (bs : List UInt8) (R : Mem 64 → Prop),
    bs.length = sz.toNat ∧ (bytes data bs ⋆ R) m ∧
    Q (utf8DecodeCpAt bs idx.toNat, ()) m

public theorem r2bUtf8DecodeCpSpec_xfree : Spec.XFree r2bUtf8DecodeCpSpec := by xfree

/-! ### `lcnf_str_alloc` -/

@[expose] public def lcnfStrAllocSpec : Spec [i64, i64, i64] [i64] := fun (rt, sz, len, ()) m Q X =>
  if strMaxCap ≤ sz.toNat then
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
  else
    let reqBytes := strAllocBytes (sz.toNat + 1)
    ∃ (st : RtC0State) (R : Mem 64 → Prop),
      (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
      (rtC0Inv rt st ⋆ R) m ∧
      ∀ p st' m',
        p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta st →
        st'.rem ≤ st.rem → st.rem - reqBytes ≤ st'.rem →
        (rtC0Inv rt st' ⋆ cell64 p strHeaderWord ⋆
          cell64 (p + 8#64) (sz + 1#64) ⋆ cell64 (p + 16#64) (sz + 1#64) ⋆
          cell64 (p + 24#64) len ⋆ region (p + 32#64) sz.toNat ⋆
          bytes (p + 32#64 + sz) [(0 : UInt8)] ⋆
          region (p + 32#64 + sz + 1#64) (reqBytes - (32 + sz.toNat + 1)) ⋆ R) m' →
        Q (p, ()) m'

/-! ### `lcnf_char_op` -/

@[expose] public def lcnfCharOpSpec : Spec [i64, i64, i64] [i64] := fun (rt, op, arg, ()) m Q X =>
  if op = 0#64 ∨ op = 1#64 then Q (charOpVal op arg, ()) m
  else X "lcnf_panic" [i64, i64] (rt, 1#64, ()) m

/-! ### `lcnf_string_push` -/

@[expose] public def lcnfStringPushSpec : Spec [i64, i64, i64] [i64] := fun (rt, s, c, ()) m Q X =>
  ∃ (st : RtC0State) (sObj : LcnfObj) (R : Mem 64 → Prop),
    sObj.addr = s ∧ StrCanon sObj ∧
    (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ R) m ∧
    let cp := (c &&& 0xffffffff#64).toNat
    let bs := strPayload sObj ++ utf8EncodeBytes cp
    let newSz := bs.length
    if strMaxCap ≤ newSz then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let inPlace := sObj.rc = 1#32 ∧ newSz + 1 ≤ sObj.cap
      let newCap := if inPlace then sObj.cap else strGrowCap sObj.rc sObj.cap (newSz + 1)
      let reqBytes := strAllocBytes newCap
      (¬ inPlace → (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        (sObj.rc = 1#32 → 1 ≤ st.workCap)) ∧
      ∀ r st' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        (inPlace → r = s ∧ st' = st) →
        let rObj := mkStrObj r 1#32 newCap bs ((sObj.strLen + 1) % 2 ^ 64)
        let oldKeep :=
          if sObj.rc = 1#32 then emp else lcnfObjMem (sObj.withRc (decNonExclRc sObj.rc))
        StrCanon rObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ oldKeep ⋆ R) m' → Q (r, ()) m'

/-! ### `lcnf_string_append` -/

@[expose] public def lcnfStringAppendSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, s1, s2, ()) m Q X =>
  ∃ (st : RtC0State) (s1Obj s2Obj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    s1Obj ∈ objs ∧ s1Obj.addr = s1 ∧ StrCanon s1Obj ∧
    s2Obj ∈ objs ∧ s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    let p1 := strPayload s1Obj
    let p2 := strPayload s2Obj
    if p2.length = 0 then
      Q (s1, ()) m
    else if strMaxCap ≤ p1.length + p2.length then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let newPayload := p1 ++ p2
      let newLen := (s1Obj.strLen + s2Obj.strLen) % 2 ^ 64
      let inPlace := s1Obj.rc = 1#32 ∧ newPayload.length + 1 ≤ s1Obj.cap
      let newCap :=
        if inPlace then s1Obj.cap else strGrowCap s1Obj.rc s1Obj.cap (newPayload.length + 1)
      let reqBytes := strAllocBytes newCap
      (¬ inPlace → (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        (s1Obj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound s1 objs)) ∧
      ∀ r st' objs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        (inPlace →
          r = s1 ∧ st' = st ∧
          objs' = objs.map (fun o =>
            if o.addr = s1 then mkStrObj s1 1#32 s1Obj.cap newPayload newLen else o)) →
        (¬ inPlace → ∃ objs1, DecObjRel s1 objs objs1 ∧
          objs' = mkStrObj r 1#32 newCap newPayload newLen :: objs1) →
        (rtC0Inv rt st' ⋆ lcnfHeap objs' ⋆ R) m' → Q (r, ()) m'

/-! ### `lcnf_string_cmp_op` -/

@[expose] public def lcnfStringCmpOpSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, op, s1, s2, ()) m Q X =>
    if op = 0#64 ∨ op = 1#64 ∨ op = 2#64 then
      if s1 = s2 then Q (strCmpOpVal op [] [], ()) m
      else
        ∃ (s1Obj s2Obj : LcnfObj) (R : Mem 64 → Prop),
          s1Obj.addr = s1 ∧ StrCanon s1Obj ∧ s2Obj.addr = s2 ∧ StrCanon s2Obj ∧
          (lcnfObjMem s1Obj ⋆ lcnfObjMem s2Obj ⋆ R) m ∧
          Q (strCmpOpVal op (strPayload s1Obj) (strPayload s2Obj), ()) m
    else X "lcnf_panic" [i64, i64] (rt, 1#64, ()) m

/-! ### `lcnf_string_pos_op` -/

@[expose] public def mpzAllocPost (rt : BitVec 64) (st : RtC0State)
    (sObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop)
    (newLimbs : List (BitVec 64)) (m : Mem 64)
    (Q : Post [i64]) (X : XPost) : Prop :=
  if 33554429 < newLimbs.length then
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
  else
    let reqBytes := mpzAllocBytes newLimbs.length
    (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
    ∀ r st' m',
      r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
      let rObj := mkMpzObj r 1#32 newLimbs
      MpzCanon rObj →
      (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
      Q (r, ()) m'

@[expose] public def lcnfStringPosOpSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, op, s, idxV, endV, ()) m Q X =>
    ∃ (st : RtC0State) (sObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
      sObj.addr = s ∧ StrCanon sObj ∧
      (∀ o ∈ objs, o.Wf) ∧
      (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m ∧
      let bs := strPayload sObj
      if op = 1#64 ∧ ((idxV &&& 1#64) = 0#64 ∨ idxV = 0xffffffffffffffff#64) then
        if (idxV &&& 1#64) = 0#64 then
          ∃ iObj ∈ objs, iObj.addr = idxV ∧ MpzCanon iObj ∧
            mpzAllocPost rt st sObj objs R (mpzLimbsSucc (iObj.limbs.take iObj.arrSize)) m Q X
        else
          mpzAllocPost rt st sObj objs R [0x8000000000000000#64] m Q X
      else if op = 0#64 ∨ op = 1#64 ∨ op = 2#64 ∨ op = 4#64 ∨ op = 5#64 then
        ∀ m', (rtC0Inv rt st ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
          Q (strPosOpVal op bs idxV endV, ()) m'
      else if op = 3#64 then
        let range := strPosExtractRange bs idxV endV
        let b := range.1
        let e := range.2
        let sub := if b < e then (bs.take e).drop b else []
        let subLen := if b < e then utf8CountFrom (bs.take e) b else 0
        let reqBytes := strAllocBytes (sub.length + 1)
        (st.hasFree reqBytes ∨ reqBytes ≤ st.rem) ∧
        ∀ r st' m',
          r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
          let rObj := mkStrObj r 1#32 (sub.length + 1) sub subLen
          StrCanon rObj →
          (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' →
          Q (r, ()) m'
      else
        X "lcnf_panic" [i64, i64] (rt, 1#64, ()) m

/-! ### `lcnf_string_to_list` -/

@[expose] public def lcnfStringToListSpec : Spec [i64, i64] [i64] := fun (rt, s, ()) m Q _ =>
  ∃ (st : RtC0State) (sObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    sObj ∈ objs ∧ sObj.addr = s ∧ StrCanon sObj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (sObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound s objs) ∧
    let bs := strPayload sObj
    let cps := utf8DecodeFrom bs 0
    24 * cps.length ≤ st.rem ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' resObjs objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      ExclListMem res cps resObjs →
      DecObjRel s objs objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'

public theorem lcnfStringToListSpec_xfree : Spec.XFree lcnfStringToListSpec := by xfree

/-! ### `lcnf_string_mk` -/

@[expose] public def lcnfStringMkSpec : Spec [i64, i64] [i64] := fun (rt, cs, ()) m Q X =>
  ∃ (st : RtC0State) (cps : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    IsListInHeap objs cs cps ∧
    (∀ o ∈ objs, o.Wf) ∧
    (cs ≠ 1#64 →
      ∃ o ∈ objs, o.addr = cs ∧
        (o.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound cs objs)) ∧
    let bs := utf8EncodeList cps
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    if strMaxCap ≤ bs.length then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let bytes := strAllocBytes (bs.length + 1)
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ r st' objs' m',
        r ≠ 0#64 → r.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let rObj := mkStrObj r 1#32 (bs.length + 1) bs (cps.length % 2 ^ 64)
        StrCanon rObj →
        DecObjRel cs objs objs' →
        (rtC0Inv rt st' ⋆ lcnfObjMem rObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (r, ()) m'

/-! ### `lcnf_ba_data` -/

@[expose] public def lcnfBaDataSpec : Spec [i64, i64] [i64] := fun (rt, ba, ()) m Q X =>
  ∃ (st : RtC0State) (baObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    baObj ∈ objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (baObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound ba objs) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    let n := baObj.scalarData.length
    if arrMaxCap < n then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let bytes := arrAllocBytes n
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ arr st' objs' m',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let elems := baObj.scalarData.map (fun b => boxNat b.toNat)
        let arrObj := mkArrObj arr 1#32 n elems
        ArrCanon arrObj →
        DecObjRel ba objs objs' →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (arr, ()) m'

/-! ### `lcnf_array_mk` -/

@[expose] public def lcnfArrayMkSpec : Spec [i64, i64] [i64] := fun (rt, list, ()) m Q X =>
  ∃ (st : RtC0State) (elems : List (BitVec 64)) (objs : List LcnfObj) (R : Mem 64 → Prop),
    IsListInHeap objs list elems ∧
    (∀ o ∈ objs, o.Wf) ∧
    (∀ v ∈ elems, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ objs, o.addr = v) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    if arrMaxCap < elems.length then
      X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
    else
      let objs1 := incElemsList elems objs
      (list ≠ 1#64 →
        ∃ o ∈ objs1, o.addr = list ∧
          (o.rc = 1#32 → objs1.length ≤ st.workCap ∧ lcnfHeapClosed objs1 ∧ RcSound list objs1)) ∧
      let bytes := arrAllocBytes elems.length
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ arr st' objs' m',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let arrObj := mkArrObj arr 1#32 elems.length elems
        ArrCanon arrObj →
        DecObjRel list objs1 objs' →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (arr, ()) m'

/-! ### `lcnf_array_to_list` -/

@[expose] public def lcnfArrayToListSpec : Spec [i64, i64] [i64] := fun (rt, arr, ()) m Q _ =>
  ∃ (st : RtC0State) (arrObj : LcnfObj) (objs : List LcnfObj) (R : Mem 64 → Prop),
    arrObj ∈ objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧
    (∀ o ∈ objs, o.Wf) ∧
    (∀ v ∈ arrObj.fields, v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 ∨ ∃ o ∈ objs, o.addr = v) ∧
    let objs1 := incElemsList arrObj.fields.reverse objs
    (∃ o ∈ objs1, o.addr = arr ∧
      (o.rc = 1#32 → objs1.length ≤ st.workCap ∧ lcnfHeapClosed objs1 ∧ RcSound arr objs1)) ∧
    24 * arrObj.fields.length ≤ st.rem ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    ∀ res st' resObjs objs' m',
      st'.PreservesMeta st → st'.rem ≤ st.rem →
      ExclListMem res arrObj.fields resObjs →
      DecObjRel arr objs1 objs' →
      (rtC0Inv rt st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ R) m' → Q (res, ()) m'

public theorem lcnfArrayToListSpec_xfree : Spec.XFree lcnfArrayToListSpec := by xfree

/-! ### `lcnf_array_replicate` -/

@[expose] public def lcnfArrayReplicateSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, n, v, ()) m Q X =>
  if (n &&& 1#64) = 0#64 ∨ arrMaxCap < (n >>> 1).toNat then
    X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
  else
    let cnt := (n >>> 1).toNat
    let bytes := arrAllocBytes cnt
    ∃ (st : RtC0State) (objs : List LcnfObj) (R : Mem 64 → Prop),
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      (∀ o ∈ objs, o.Wf) ∧
      (cnt = 0 ∧ v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 →
        ∃ o ∈ objs, o.addr = v ∧
          (o.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound v objs)) ∧
      (1 < cnt ∧ v ≠ 0#64 ∧ (v &&& 1#64) = 0#64 →
        ∃ o ∈ objs, o.addr = v ∧
          (o.rc ≠ 0#32 ∧ 2147483647 - o.rc.toNat < cnt - 1 →
            objs.length ≤ st.workCap ∧ lcnfHeapClosed objs)) ∧
      (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
      ∀ arr st' objs' m',
        arr ≠ 0#64 → arr.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let arrObj := mkArrObj arr 1#32 cnt (List.replicate cnt v)
        ArrCanon arrObj →
        (cnt = 0 → DecObjRel v objs objs') →
        (cnt = 1 → objs' = objs) →
        (1 < cnt →
          if v = 0#64 ∨ (v &&& 1#64) ≠ 0#64 then objs' = objs
          else ∃ o ∈ objs, o.addr = v ∧
            if o.rc = 0#32 ∨ o.rc.toNat + (cnt - 1) ≤ 2147483647 then
              objs' = addRcObjList v (cnt - 1) objs
            else MarkPersistRel v objs objs') →
        (rtC0Inv rt st' ⋆ lcnfObjMem arrObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (arr, ()) m'

/-! ### `lcnf_nat_to_str` -/

@[expose] public def lcnfNatToStrSpec : Spec [i64, i64] [i64] := fun (rt, n, ()) m Q X =>
  ∃ (st : RtC0State) (val : Nat) (objs : List LcnfObj) (R : Mem 64 → Prop),
    NatInHeap n val objs ∧
    (∀ o ∈ objs, o.Wf) ∧
    (rtC0Inv rt st ⋆ lcnfHeap objs ⋆ R) m ∧
    let dec := natToDecimalBytes val
    if (n &&& 1#64) ≠ 0#64 then
      let bytes := strAllocBytes (dec.length + 1)
      (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
      ∀ s st' m',
        s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
        let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
        StrCanon sObj →
        (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs ⋆ R) m' → Q (s, ()) m'
    else
      ∃ nObj, nObj ∈ objs ∧ nObj.addr = n ∧ MpzCanon nObj ∧
        let cn := trimZeroLimbsLen nObj.limbs nObj.arrSize
        (nObj.rc = 1#32 → objs.length ≤ st.workCap ∧ lcnfHeapClosed objs ∧ RcSound n objs) ∧
        if cn = 0 then
          let bytes := strAllocBytes 2
          (st.hasFree bytes ∨ bytes ≤ st.rem) ∧
          ∀ s st' objs' m',
            s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
            let sObj := mkStrObj s 1#32 2 [UInt8.ofNat 48] 1
            StrCanon sObj → DecObjRel n objs objs' →
            (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (s, ()) m'
        else if mpzMaxLimbsNat < cn then
          X "lcnf_panic" [i64, i64] (rt, panicCapCode, ()) m
        else
          let needRem := mpzAllocBytes cn + sarrayAllocBytes (20 * cn) + strAllocBytes (20 * cn + 1)
          needRem ≤ st.rem ∧
          ∀ s st' objs' m',
            s ≠ 0#64 → s.toNat % 8 = 0 → st'.PreservesMeta st → st'.rem ≤ st.rem →
            let sObj := mkStrObj s 1#32 (dec.length + 1) dec dec.length
            StrCanon sObj → DecObjRel n objs objs' →
            (rtC0Inv rt st' ⋆ lcnfObjMem sObj ⋆ lcnfHeap objs' ⋆ R) m' → Q (s, ()) m'

/-! ### `Strings` Spec Table & Lemmas -/

/-- Canonical `19`-row `SpecEntry` table (`noExit = false`). -/
@[expose] public def specs : List SpecEntry :=
  [ ⟨"r2b_alloc_mpz", [i64, i64, i64], [i64], r2bAllocMpzSpec, false⟩
  , ⟨"r2b_str_alloc_cap", [i64, i64, i64, i64], [i64], r2bStrAllocCapSpec, false⟩
  , ⟨"r2b_utf8_len", [i64], [i64], r2bUtf8LenSpec, false⟩
  , ⟨"r2b_utf8_write", [i64, i64], [i64], r2bUtf8WriteSpec, false⟩
  , ⟨"r2b_utf8_decode_step", [i64, i64, i64], [i64], r2bUtf8DecodeStepSpec, false⟩
  , ⟨"r2b_utf8_decode_cp", [i64, i64, i64], [i64], r2bUtf8DecodeCpSpec, false⟩
  , ⟨"lcnf_str_alloc", [i64, i64, i64], [i64], lcnfStrAllocSpec, false⟩
  , ⟨"lcnf_char_op", [i64, i64, i64], [i64], lcnfCharOpSpec, false⟩
  , ⟨"lcnf_string_push", [i64, i64, i64], [i64], lcnfStringPushSpec, false⟩
  , ⟨"lcnf_string_append", [i64, i64, i64], [i64], lcnfStringAppendSpec, false⟩
  , ⟨"lcnf_string_cmp_op", [i64, i64, i64, i64], [i64], lcnfStringCmpOpSpec, false⟩
  , ⟨"lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64], lcnfStringPosOpSpec, false⟩
  , ⟨"lcnf_string_to_list", [i64, i64], [i64], lcnfStringToListSpec, false⟩
  , ⟨"lcnf_string_mk", [i64, i64], [i64], lcnfStringMkSpec, false⟩
  , ⟨"lcnf_ba_data", [i64, i64], [i64], lcnfBaDataSpec, false⟩
  , ⟨"lcnf_array_mk", [i64, i64], [i64], lcnfArrayMkSpec, false⟩
  , ⟨"lcnf_array_to_list", [i64, i64], [i64], lcnfArrayToListSpec, false⟩
  , ⟨"lcnf_array_replicate", [i64, i64, i64], [i64], lcnfArrayReplicateSpec, false⟩
  , ⟨"lcnf_nat_to_str", [i64, i64], [i64], lcnfNatToStrSpec, false⟩ ]

public theorem specs_nodup : (specs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem specs_noExit_false : specs.all (fun e => !e.noExit) = true := rfl

public theorem mem_r2b_alloc_mpz :
    ⟨"r2b_alloc_mpz", [i64, i64, i64], [i64], r2bAllocMpzSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_r2b_alloc_mpz {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_alloc_mpz" r2bAllocMpzSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_alloc_mpz rfl

public theorem mem_r2b_str_alloc_cap :
    ⟨"r2b_str_alloc_cap", [i64, i64, i64, i64], [i64], r2bStrAllocCapSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_r2b_str_alloc_cap {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_str_alloc_cap" r2bStrAllocCapSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_str_alloc_cap rfl

public theorem mem_r2b_utf8_len :
    ⟨"r2b_utf8_len", [i64], [i64], r2bUtf8LenSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_r2b_utf8_len {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_len" r2bUtf8LenSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_len rfl

public theorem mem_r2b_utf8_write :
    ⟨"r2b_utf8_write", [i64, i64], [i64], r2bUtf8WriteSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_r2b_utf8_write {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_write" r2bUtf8WriteSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_write rfl

public theorem mem_r2b_utf8_decode_step :
    ⟨"r2b_utf8_decode_step", [i64, i64, i64], [i64], r2bUtf8DecodeStepSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_r2b_utf8_decode_step {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_decode_step" r2bUtf8DecodeStepSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_decode_step rfl

public theorem mem_r2b_utf8_decode_cp :
    ⟨"r2b_utf8_decode_cp", [i64, i64, i64], [i64], r2bUtf8DecodeCpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_r2b_utf8_decode_cp {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "r2b_utf8_decode_cp" r2bUtf8DecodeCpSpec :=
  Env.Sat.has_of_noExit_false h mem_r2b_utf8_decode_cp rfl

public theorem mem_lcnf_str_alloc :
    ⟨"lcnf_str_alloc", [i64, i64, i64], [i64], lcnfStrAllocSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_lcnf_str_alloc {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_str_alloc" lcnfStrAllocSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_str_alloc rfl

public theorem mem_lcnf_char_op :
    ⟨"lcnf_char_op", [i64, i64, i64], [i64], lcnfCharOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_lcnf_char_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_char_op" lcnfCharOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_char_op rfl

public theorem mem_lcnf_string_push :
    ⟨"lcnf_string_push", [i64, i64, i64], [i64], lcnfStringPushSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_lcnf_string_push {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_push" lcnfStringPushSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_push rfl

public theorem mem_lcnf_string_append :
    ⟨"lcnf_string_append", [i64, i64, i64], [i64], lcnfStringAppendSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_lcnf_string_append {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_append" lcnfStringAppendSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_append rfl

public theorem mem_lcnf_string_cmp_op :
    ⟨"lcnf_string_cmp_op", [i64, i64, i64, i64], [i64], lcnfStringCmpOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 10) rfl

public theorem has_lcnf_string_cmp_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_cmp_op" lcnfStringCmpOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_cmp_op rfl

public theorem mem_lcnf_string_pos_op :
    ⟨"lcnf_string_pos_op", [i64, i64, i64, i64, i64], [i64], lcnfStringPosOpSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 11) rfl

public theorem has_lcnf_string_pos_op {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_pos_op" lcnfStringPosOpSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_pos_op rfl

public theorem mem_lcnf_string_to_list :
    ⟨"lcnf_string_to_list", [i64, i64], [i64], lcnfStringToListSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 12) rfl

public theorem has_lcnf_string_to_list {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_to_list" lcnfStringToListSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_to_list rfl

public theorem mem_lcnf_string_mk :
    ⟨"lcnf_string_mk", [i64, i64], [i64], lcnfStringMkSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 13) rfl

public theorem has_lcnf_string_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_string_mk" lcnfStringMkSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_string_mk rfl

public theorem mem_lcnf_ba_data :
    ⟨"lcnf_ba_data", [i64, i64], [i64], lcnfBaDataSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 14) rfl

public theorem has_lcnf_ba_data {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_ba_data" lcnfBaDataSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_ba_data rfl

public theorem mem_lcnf_array_mk :
    ⟨"lcnf_array_mk", [i64, i64], [i64], lcnfArrayMkSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 15) rfl

public theorem has_lcnf_array_mk {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_mk" lcnfArrayMkSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_mk rfl

public theorem mem_lcnf_array_to_list :
    ⟨"lcnf_array_to_list", [i64, i64], [i64], lcnfArrayToListSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 16) rfl

public theorem has_lcnf_array_to_list {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_to_list" lcnfArrayToListSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_to_list rfl

public theorem mem_lcnf_array_replicate :
    ⟨"lcnf_array_replicate", [i64, i64, i64], [i64], lcnfArrayReplicateSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 17) rfl

public theorem has_lcnf_array_replicate {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_array_replicate" lcnfArrayReplicateSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_array_replicate rfl

public theorem mem_lcnf_nat_to_str :
    ⟨"lcnf_nat_to_str", [i64, i64], [i64], lcnfNatToStrSpec, false⟩ ∈ specs :=
  List.mem_of_getElem? (i := 18) rfl

public theorem has_lcnf_nat_to_str {Γ : Env} (h : Γ.Sat specs) :
    Γ.Has "lcnf_nat_to_str" lcnfNatToStrSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_nat_to_str rfl

/-- The `10` extern rows required by `Strings` (`noExit = false`). -/
@[expose] public def externSpecs : List SpecEntry :=
  [ ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩
  , ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩
  , ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩
  , ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩
  , ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩
  , ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩
  , ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩
  , ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩
  , ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩
  , ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ]

public theorem externSpecs_nodup : (externSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

public theorem mem_lcnf_alloc :
    ⟨"lcnf_alloc", [i64, i64], [i64], lcnfAllocRemSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 0) rfl

public theorem has_lcnf_alloc {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_alloc" lcnfAllocRemSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_alloc rfl

public theorem mem_lcnf_free_obj :
    ⟨"lcnf_free_obj", [i64, i64], [], lcnfFreeObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 1) rfl

public theorem has_lcnf_free_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_free_obj" lcnfFreeObjSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_free_obj rfl

public theorem mem_lcnf_dec_ref_cold :
    ⟨"lcnf_dec_ref_cold", [i64, i64], [], lcnfDecRefColdSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 2) rfl

public theorem has_lcnf_dec_ref_cold {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_dec_ref_cold" lcnfDecRefColdSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_dec_ref_cold rfl

public theorem mem_lcnf_mark_persistent :
    ⟨"lcnf_mark_persistent", [i64, i64], [], lcnfMarkPersistentSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 3) rfl

public theorem has_lcnf_mark_persistent {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "lcnf_mark_persistent" lcnfMarkPersistentSpec :=
  Env.Sat.has_of_noExit_false h mem_lcnf_mark_persistent rfl

public theorem mem_r2_inc_obj :
    ⟨"r2_inc_obj", [i64], [], r2IncObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 4) rfl

public theorem has_r2_inc_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_inc_obj" r2IncObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_inc_obj rfl

public theorem mem_r2_dec_obj :
    ⟨"r2_dec_obj", [i64, i64], [], r2DecObjSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 5) rfl

public theorem has_r2_dec_obj {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_dec_obj" r2DecObjSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_dec_obj rfl

public theorem mem_r2_mem_copy_bytes :
    ⟨"r2_mem_copy_bytes", [i64, i64, i64], [], r2MemCopyBytesSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 6) rfl

public theorem has_r2_mem_copy_bytes {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_mem_copy_bytes" r2MemCopyBytesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_mem_copy_bytes rfl

public theorem mem_r2_cmp_byte_slices :
    ⟨"r2_cmp_byte_slices", [i64, i64, i64, i64], [i64], r2CmpByteSlicesSpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 7) rfl

public theorem has_r2_cmp_byte_slices {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_cmp_byte_slices" r2CmpByteSlicesSpec :=
  Env.Sat.has_of_noExit_false h mem_r2_cmp_byte_slices rfl

public theorem mem_r2_alloc_sarray :
    ⟨"r2_alloc_sarray", [i64, i64, i64], [i64], r2AllocSarraySpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 8) rfl

public theorem has_r2_alloc_sarray {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_alloc_sarray" r2AllocSarraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_sarray rfl

public theorem mem_r2_alloc_array :
    ⟨"r2_alloc_array", [i64, i64, i64], [i64], r2AllocArraySpec, false⟩ ∈ externSpecs :=
  List.mem_of_getElem? (i := 9) rfl

public theorem has_r2_alloc_array {Γ : Env} (h : Γ.Sat externSpecs) :
    Γ.Has "r2_alloc_array" r2AllocArraySpec :=
  Env.Sat.has_of_noExit_false h mem_r2_alloc_array rfl

/-- Complete `29`-row `Strings` specification table (`specs ++ externSpecs`). -/
@[expose] public def allSpecs : List SpecEntry := specs ++ externSpecs

public theorem allSpecs_nodup : (allSpecs.map SpecEntry.name).Nodup := by
  refine listNodup_nodup ?_
  decide

end LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
