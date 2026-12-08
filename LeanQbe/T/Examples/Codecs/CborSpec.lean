/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec

namespace LeanQbe.T.Examples.Codecs

@[expose] public section

/-- Sentinel 64-bit unsigned error code returned by zero-alloc CBOR routines. -/
def cborErrU64 : UInt64 := 0xffffffffffffffff

/-- Frame kind tags used by the iterative deterministic CBOR validator. -/
def cborFrmArr : Nat := 0
def cborFrmMapKeyFirst : Nat := 1
def cborFrmMapKeyNext : Nat := 2
def cborFrmMapVal : Nat := 3

/-- Serialize the low `k` bytes of `v` in big-endian order. -/
def beBytesNat : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => UInt8.ofNat ((v / 256 ^ k) % 256) :: beBytesNat k (v % 256 ^ k)

/-- Helper for big-endian `List UInt8` decoding with accumulator. -/
def decodeBeNatGo (acc : Nat) : List UInt8 → Nat
  | [] => acc
  | b :: bs => decodeBeNatGo (acc * 256 + b.toNat) bs

/-- Decode a big-endian byte list into an unsigned `Nat`. -/
def decodeBeNat (bs : List UInt8) : Nat :=
  decodeBeNatGo 0 bs

/-- Canonical header byte length for an unsigned CBOR argument `val < 2^64`. -/
def cborHeadLen (val : Nat) : Nat :=
  if val < 24 then 1
  else if val < 0x100 then 2
  else if val < 0x10000 then 3
  else if val < 0x100000000 then 5
  else 9

/-- Number of additional argument bytes implied by CBOR additional info `ai`. -/
def cborArgBytes (ai : Nat) : Nat :=
  if ai == 24 then 1
  else if ai == 25 then 2
  else if ai == 26 then 4
  else if ai == 27 then 8
  else 0

/-- Strict lower bound required for canonical CBOR argument with `ai ∈ 24..27`. -/
def cborArgMin (ai : Nat) : Nat :=
  if ai == 24 then 24
  else if ai == 25 then 256
  else if ai == 26 then 65536
  else if ai == 27 then 4294967296
  else 0

/-- Canonical argument validity predicate for header encode/decode API (`mt < 7`,
or `mt = 7` simple value in `0..23 ∪ 32..255`). -/
def cborHeadArgValid (mt val : Nat) : Bool :=
  mt < 7 || (mt == 7 && (val < 24 || (32 ≤ val && val < 256)))

/-- Canonical CBOR header byte serialization (requires `mt < 8`, `val < 2^64`). -/
def cborHeadBytes (mt val : Nat) : List UInt8 :=
  let m := (mt % 8) * 32
  if val < 24 then [UInt8.ofNat (m + val)]
  else if val < 0x100 then UInt8.ofNat (m + 24) :: beBytesNat 1 val
  else if val < 0x10000 then UInt8.ofNat (m + 25) :: beBytesNat 2 val
  else if val < 0x100000000 then UInt8.ofNat (m + 26) :: beBytesNat 4 val
  else UInt8.ofNat (m + 27) :: beBytesNat 8 val

/-- Checked canonical CBOR header encoder (RFC 8949 §4.2.1). -/
def cborEncodeHead (mt val : Nat) : Option (List UInt8) :=
  if cborHeadArgValid mt val && val < 0x10000000000000000 then
    some (cborHeadBytes mt val)
  else none

/-- Checked canonical CBOR integer/simple header decoder. Rejects truncated inputs,
overlong encodings, reserved `ai ≥ 28` (including indefinite `31`), invalid
2-byte simple values `< 32`, and `mt = 7` float additional infos `25..27`. -/
def cborDecodeHead : List UInt8 → Option (Nat × Nat × List UInt8)
  | [] => none
  | ib :: rest =>
      let mt := ib.toNat / 32
      let ai := ib.toNat % 32
      if ai < 24 then some (mt, ai, rest)
      else if mt == 7 && ai != 24 then none
      else if ai ≤ 27 then
        let k := cborArgBytes ai
        let minV := if mt == 7 then 32 else cborArgMin ai
        if rest.length < k then none
        else
          let v := decodeBeNat (rest.take k)
          if v < minV then none else some (mt, v, rest.drop k)
      else none

/-- Encode a byte string (`isText = false`) or strict UTF-8 text string (`isText = true`)
as a deterministic CBOR item. -/
def cborEncodeBytes (isText : Bool) (bs : List UInt8) : Option (List UInt8) :=
  if isText && !validUtf8 bs then none
  else if bs.length < 0x10000000000000000 then
    some (cborHeadBytes (if isText then 3 else 2) bs.length ++ bs)
  else none

/-- Decode a canonical CBOR byte (`expectedMt = 2`) or text (`expectedMt = 3`) item,
enforcing exact buffer consumption and strict UTF-8 validity when `expectedMt = 3`. -/
def cborDecodeBytes (expectedMt : Nat) (enc : List UInt8) : Option (List UInt8) :=
  if expectedMt != 2 && expectedMt != 3 then none
  else match cborDecodeHead enc with
  | none => none
  | some (mt, len, payload) =>
      if mt != expectedMt || payload.length != len then none
      else if expectedMt == 3 && !validUtf8 payload then none
      else some payload

/-- RFC 8949 §4.2.1 strict bytewise lexicographic comparison on encoded CBOR keys. -/
def cborLexLt : List UInt8 → List UInt8 → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true else if a > b then false else cborLexLt as bs

/-- Extract subslice `bs[lo .. hi)`. -/
def sliceRange (bs : List UInt8) (lo hi : Nat) : List UInt8 :=
  (bs.drop lo).take (hi - lo)

/-- Check RFC 8949 §4.2.1 canonical float16 bit-pattern validity (NaN must be `0x7e00`). -/
def cborF16Canonical (h : UInt64) : Bool :=
  let mag := h &&& 0x7fff
  !(mag > 0x7c00 && h != 0x7e00)

/-- Check RFC 8949 §4.2.1 canonical float32 bit-pattern validity (rejects all NaNs
and any value losslessly representable in binary16). -/
def cborF32Canonical (f : UInt64) : Bool :=
  let u := f &&& 0x7fffffff
  if u > 0x7f800000 then false
  else if u == 0 || u == 0x7f800000 then false
  else
    let exp32 := u >>> 23
    let mant32 := u &&& 0x7fffff
    if 113 ≤ exp32 && exp32 ≤ 142 then
      (mant32 &&& 0x1fff) != 0
    else if 103 ≤ exp32 && exp32 ≤ 112 then
      let sh := 126 - exp32
      let mask := (1 <<< sh) - 1
      (mant32 &&& mask) != 0
    else true

/-- Check RFC 8949 §4.2.1 canonical float64 bit-pattern validity (rejects all NaNs
and any value losslessly representable in binary32 or binary16). -/
def cborF64Canonical (f : UInt64) : Bool :=
  let u := f &&& 0x7fffffffffffffff
  if u > 0x7ff0000000000000 then false
  else if u == 0 || u == 0x7ff0000000000000 then false
  else
    let exp64 := u >>> 52
    let mant64 := u &&& 0x000fffffffffffff
    if 897 ≤ exp64 && exp64 ≤ 1150 then
      (mant64 &&& 0x1fffffff) != 0
    else if 874 ≤ exp64 && exp64 ≤ 896 then
      let sh := 926 - exp64
      let mask := (1 <<< sh) - 1
      (mant64 &&& mask) != 0
    else true

/-- Decode and validate any canonical RFC 8949 §4.2.1 head at position `pos` of `bs`,
returning `(mt, val, nextPos)` on success. Handles integers, lengths, simple values,
and canonical shortest IEEE-754 floats. -/
def cborDecodeDetHeadAt (bs : List UInt8) (pos : Nat) : Option (Nat × Nat × Nat) :=
  if h : pos < bs.length then
    let ib := bs[pos]
    let mt := ib.toNat / 32
    let ai := ib.toNat % 32
    let restPos := pos + 1
    if ai < 24 then some (mt, ai, restPos)
    else if ai ≤ 27 then
      let k := cborArgBytes ai
      if restPos + k ≤ bs.length then
        let v := decodeBeNat (sliceRange bs restPos (restPos + k))
        if mt == 7 then
          if ai == 24 then if v < 32 then none else some (7, v, restPos + 1)
          else if ai == 25 then
            if cborF16Canonical (UInt64.ofNat v) then some (7, v, restPos + 2) else none
          else if ai == 26 then
            if cborF32Canonical (UInt64.ofNat v) then some (7, v, restPos + 4) else none
          else
            if cborF64Canonical (UInt64.ofNat v) then some (7, v, restPos + 8) else none
        else
          if v < cborArgMin ai then none else some (mt, v, restPos + k)
      else none
    else none
  else none

/-- Stack frame for the bounded iterative deterministic CBOR validator. -/
structure CborFrame where
  kind : Nat
  rem : Nat
  prevStart : Nat
  prevEnd : Nat
  curStart : Nat
  deriving DecidableEq, Repr

/-- Advance completion stack after an item finishes at `pos`. Returns updated stack
or `none` if a map has unsorted or duplicate keys. -/
def cborPopFrames (bs : List UInt8) (pos : Nat) : List CborFrame → Option (List CborFrame)
  | [] => some []
  | fr :: rest =>
      if fr.kind == cborFrmArr then
        if fr.rem ≤ 1 then cborPopFrames bs pos rest
        else some ({ fr with rem := fr.rem - 1 } :: rest)
      else if fr.kind == cborFrmMapKeyFirst then
        some ({ fr with
          kind := cborFrmMapVal, prevStart := fr.curStart, prevEnd := pos } :: rest)
      else if fr.kind == cborFrmMapKeyNext then
        let prevKey := sliceRange bs fr.prevStart fr.prevEnd
        let curKey := sliceRange bs fr.curStart pos
        if cborLexLt prevKey curKey then
          some ({ fr with
            kind := cborFrmMapVal, prevStart := fr.curStart, prevEnd := pos } :: rest)
        else none
      else
        if fr.rem ≤ 1 then cborPopFrames bs pos rest
        else some ({ fr with
          kind := cborFrmMapKeyNext, rem := fr.rem - 1, curStart := pos } :: rest)

/-- One parser step in the iterative deterministic CBOR validator. Returns
`some (nextPos, nextStk, finished)` or `none` on error. -/
def cborStepDet (maxDepth : Nat) (bs : List UInt8) (pos : Nat) (stk : List CborFrame) :
    Option (Nat × List CborFrame × Bool) :=
  match cborDecodeDetHeadAt bs pos with
  | none => none
  | some (mt, val, p1) =>
      if mt == 0 || mt == 1 || mt == 7 then
        match cborPopFrames bs p1 stk with
        | none => none
        | some stk' => some (p1, stk', stk'.isEmpty)
      else if mt == 2 then
        if val ≤ bs.length - p1 then
          let p2 := p1 + val
          match cborPopFrames bs p2 stk with
          | none => none
          | some stk' => some (p2, stk', stk'.isEmpty)
        else none
      else if mt == 3 then
        if val ≤ bs.length - p1 then
          let p2 := p1 + val
          if validUtf8 (sliceRange bs p1 p2) then
            match cborPopFrames bs p2 stk with
            | none => none
            | some stk' => some (p2, stk', stk'.isEmpty)
          else none
        else none
      else if mt == 4 then
        if val == 0 then
          match cborPopFrames bs p1 stk with
          | none => none
          | some stk' => some (p1, stk', stk'.isEmpty)
        else if val ≤ bs.length - p1 && stk.length < maxDepth then
          let fr : CborFrame := ⟨cborFrmArr, val, 0, 0, 0⟩
          some (p1, fr :: stk, false)
        else none
      else if mt == 5 then
        if val == 0 then
          match cborPopFrames bs p1 stk with
          | none => none
          | some stk' => some (p1, stk', stk'.isEmpty)
        else if val ≤ (bs.length - p1) / 2 && stk.length < maxDepth then
          let fr : CborFrame := ⟨cborFrmMapKeyFirst, val, 0, 0, p1⟩
          some (p1, fr :: stk, false)
        else none
      else if mt == 6 then
        if p1 < bs.length && stk.length < maxDepth then
          let fr : CborFrame := ⟨cborFrmArr, 1, 0, 0, 0⟩
          some (p1, fr :: stk, false)
        else none
      else none

/-- Fuel-bounded execution of `cborStepDet` from `(pos, stk)`. -/
def cborRunDet (maxDepth : Nat) (bs : List UInt8) :
    Nat → Nat → List CborFrame → Bool
  | 0, _, _ => false
  | fuel + 1, pos, stk =>
      match cborStepDet maxDepth bs pos stk with
      | none => false
      | some (pos', stk', true) => pos' == bs.length && stk'.isEmpty
      | some (pos', stk', false) => cborRunDet maxDepth bs fuel pos' stk'

mutual

/-- Structural inductive specification of an RFC 8949 §4.2.1 deterministic CBOR
item occupying exact prefix `bs.take len` and remainder `bs.drop len`. -/
inductive CborDetItem : List UInt8 → Nat → Prop where
  | prim (bs : List UInt8) (mt val p1 : Nat) :
      (mt == 0 || mt == 1 || mt == 7) →
      cborDecodeDetHeadAt bs 0 = some (mt, val, p1) →
      CborDetItem bs p1
  | bstr (bs : List UInt8) (len p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (2, len, p1) →
      p1 + len ≤ bs.length →
      CborDetItem bs (p1 + len)
  | tstr (bs : List UInt8) (len p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (3, len, p1) →
      p1 + len ≤ bs.length →
      validUtf8 (sliceRange bs p1 (p1 + len)) = true →
      CborDetItem bs (p1 + len)
  | arr (bs : List UInt8) (cnt p1 endPos : Nat) :
      cborDecodeDetHeadAt bs 0 = some (4, cnt, p1) →
      CborDetSeq (bs.drop p1) cnt (endPos - p1) →
      p1 ≤ endPos →
      CborDetItem bs endPos
  | map (bs : List UInt8) (cnt p1 endPos : Nat) :
      cborDecodeDetHeadAt bs 0 = some (5, cnt, p1) →
      CborDetMap (bs.drop p1) cnt none (endPos - p1) →
      p1 ≤ endPos →
      CborDetItem bs endPos
  | tag (bs : List UInt8) (tval p1 innerLen : Nat) :
      cborDecodeDetHeadAt bs 0 = some (6, tval, p1) →
      CborDetItem (bs.drop p1) innerLen →
      CborDetItem bs (p1 + innerLen)

/-- Structural sequence of `cnt` contiguous deterministic CBOR items occupying `totLen` bytes. -/
inductive CborDetSeq : List UInt8 → Nat → Nat → Prop where
  | nil (bs : List UInt8) : CborDetSeq bs 0 0
  | cons (bs : List UInt8) (cnt len1 lenRest : Nat) :
      CborDetItem bs len1 →
      CborDetSeq (bs.drop len1) cnt lenRest →
      CborDetSeq bs (cnt + 1) (len1 + lenRest)

/-- Structural map of `cnt` key-value pairs with strictly increasing bytewise lexicographic keys. -/
inductive CborDetMap : List UInt8 → Nat → Option (List UInt8) → Nat → Prop where
  | nil (bs : List UInt8) (prev : Option (List UInt8)) : CborDetMap bs 0 prev 0
  | cons (bs : List UInt8) (cnt : Nat) (prev : Option (List UInt8)) (lk lv lrest : Nat) :
      CborDetItem bs lk →
      (match prev with | none => True | some pk => cborLexLt pk (bs.take lk) = true) →
      CborDetItem (bs.drop lk) lv →
      CborDetMap (bs.drop (lk + lv)) cnt (some (bs.take lk)) lrest →
      CborDetMap bs (cnt + 1) prev (lk + lv + lrest)

end

/-- Computable RFC 8949 §4.2.1 deterministic CBOR validator with stack depth cap. -/
def cborValidDetDepth (maxDepth : Nat) (bs : List UInt8) : Bool :=
  !bs.isEmpty && cborRunDet maxDepth bs (bs.length + 1) 0 []

/-- Unbounded-depth deterministic CBOR validator (depth `bs.length`). -/
def cborValidDet (bs : List UInt8) : Bool :=
  cborValidDetDepth bs.length bs

end

public section

theorem beBytesNat_length (k v : Nat) : (beBytesNat k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [beBytesNat, ih]

theorem cborHeadBytes_length (mt val : Nat) :
    (cborHeadBytes mt val).length = cborHeadLen val := by
  unfold cborHeadBytes cborHeadLen
  dsimp only
  split
  · simp
  · split
    · simp [beBytesNat_length]
    · split
      · simp [beBytesNat_length]
      · split <;> simp [beBytesNat_length]

private theorem decodeBeNatGo_shift (acc : Nat) (bs : List UInt8) :
    decodeBeNatGo acc bs = acc * 256 ^ bs.length + decodeBeNatGo 0 bs := by
  induction bs generalizing acc with
  | nil => simp [decodeBeNatGo]
  | cons b bs ih =>
      simp only [decodeBeNatGo, List.length_cons, Nat.zero_mul, Nat.zero_add]
      rw [ih (acc * 256 + b.toNat), ih b.toNat, Nat.pow_succ']
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ bs.length), Nat.add_assoc]

private theorem decodeBeNat_cons (b : UInt8) (bs : List UInt8) :
    decodeBeNat (b :: bs) = b.toNat * 256 ^ bs.length + decodeBeNat bs := by
  unfold decodeBeNat
  simp only [decodeBeNatGo, Nat.zero_mul, Nat.zero_add]
  exact decodeBeNatGo_shift b.toNat bs

theorem decodeBeNat_lt (xs : List UInt8) : decodeBeNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [decodeBeNat, decodeBeNatGo]
  | cons x xs ih =>
      rw [decodeBeNat_cons, List.length_cons, Nat.pow_succ']
      have hx : x.toNat < 256 := x.toFin.isLt
      have hmul : x.toNat * 256 ^ xs.length + 256 ^ xs.length ≤ 256 * 256 ^ xs.length := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right (256 ^ xs.length) hx
      omega

theorem decodeBeNat_beBytesNat (k v : Nat) :
    decodeBeNat (beBytesNat k v) = v % 256 ^ k := by
  induction k generalizing v with
  | zero => simp [beBytesNat, decodeBeNat, decodeBeNatGo, Nat.mod_one]
  | succ k ih =>
      simp only [beBytesNat, decodeBeNat_cons, beBytesNat_length, ih]
      have hpos : 0 < 256 ^ k := Nat.pow_pos (by decide)
      have hmod_idem : (v % 256 ^ k) % 256 ^ k = v % 256 ^ k := Nat.mod_mod _ _
      rw [hmod_idem]
      have hlt : (v / 256 ^ k) % 256 < 256 := Nat.mod_lt _ (by decide)
      have hof : (UInt8.ofNat ((v / 256 ^ k) % 256)).toNat = (v / 256 ^ k) % 256 := by
        simp [Nat.mod_eq_of_lt hlt]
      rw [hof, Nat.pow_succ']
      let B := 256 ^ k
      have hB : 0 < B := hpos
      have hq : v / B = 256 * (v / B / 256) + (v / B % 256) := (Nat.div_add_mod (v / B) 256).symm
      have h1 : v = B * (v / B) + v % B := (Nat.div_add_mod v B).symm
      have hqlt : (v / B % 256) + 1 ≤ 256 := Nat.mod_lt _ (by decide)
      have hmul : (v / B % 256) * B + B ≤ 256 * B := by
        calc (v / B % 256) * B + B
            = (v / B % 256 + 1) * B := (Nat.succ_mul _ _).symm
          _ ≤ 256 * B := Nat.mul_le_mul_right B hqlt
      have hsmall : (v / B % 256) * B + v % B < 256 * B := by
        have hrem : v % B < B := Nat.mod_lt v hB
        omega
      calc (v / B % 256) * B + v % B
          = ((v / B % 256) * B + v % B) % (256 * B) := (Nat.mod_eq_of_lt hsmall).symm
        _ = ((256 * B) * (v / B / 256) + ((v / B % 256) * B + v % B)) % (256 * B) := by
            rw [Nat.mul_add_mod_self_left]
        _ = (B * (256 * (v / B / 256) + v / B % 256) + v % B) % (256 * B) := by
            have hre : (256 * B) * (v / B / 256) + ((v / B % 256) * B + v % B) =
                B * (256 * (v / B / 256) + v / B % 256) + v % B := by
              calc (256 * B) * (v / B / 256) + ((v / B % 256) * B + v % B)
                  = B * (256 * (v / B / 256)) + (B * (v / B % 256) + v % B) := by
                      rw [Nat.mul_comm 256 B, Nat.mul_assoc, Nat.mul_comm (v / B % 256) B]
                _ = (B * (256 * (v / B / 256)) + B * (v / B % 256)) + v % B :=
                      (Nat.add_assoc _ _ _).symm
                _ = B * (256 * (v / B / 256) + v / B % 256) + v % B := by
                      rw [← Nat.mul_add]
            rw [hre]
        _ = v % (256 * B) := by rw [← hq, ← h1]

theorem beBytesNat_decodeBeNat (xs : List UInt8) :
    beBytesNat xs.length (decodeBeNat xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, decodeBeNat_cons, beBytesNat]
      have hx : x.toNat < 256 := x.toFin.isLt
      have hpos : 0 < 256 ^ xs.length := Nat.pow_pos (by decide)
      have hrem : decodeBeNat xs < 256 ^ xs.length := decodeBeNat_lt xs
      have hdiv : (x.toNat * 256 ^ xs.length + decodeBeNat xs) / 256 ^ xs.length = x.toNat := by
        rw [Nat.mul_comm x.toNat (256 ^ xs.length), Nat.mul_add_div hpos]
        simp [Nat.div_eq_of_lt hrem]
      have hmod : (x.toNat * 256 ^ xs.length + decodeBeNat xs) % 256 ^ xs.length =
          decodeBeNat xs := by
        rw [Nat.mul_comm x.toNat (256 ^ xs.length), Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt hrem
      rw [hdiv, Nat.mod_eq_of_lt hx, UInt8.ofNat_toNat, hmod, ih]

private theorem list_take_drop_append {α : Type _} (a b : List α) (k : Nat) (hk : a.length = k) :
    (a ++ b).take k = a ∧ (a ++ b).drop k = b := by
  subst hk
  exact ⟨List.take_left, List.drop_left⟩

theorem cborDecodeHead_cborEncodeHead {mt val : Nat} {rest : List UInt8}
    {hdr : List UInt8} (henc : cborEncodeHead mt val = some hdr) :
    cborDecodeHead (hdr ++ rest) = some (mt, val, rest) := by
  unfold cborEncodeHead at henc
  by_cases hvalid : (cborHeadArgValid mt val && decide (val < 0x10000000000000000)) = true
  · simp only [hvalid, ↓reduceIte, Option.some.injEq] at henc
    subst henc
    have harg := (Bool.and_eq_true_iff.mp hvalid).1
    have hval : val < 0x10000000000000000 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hvalid).2
    have hmt : mt < 8 := by
      unfold cborHeadArgValid at harg
      rcases Bool.or_eq_true_iff.mp harg with h7 | h7
      · exact Nat.lt_trans (of_decide_eq_true h7) (by decide)
      · have hm : mt = 7 := (Nat.beq_eq_true_eq mt 7).mp (Bool.and_eq_true_iff.mp h7).1
        omega
    have hmt_mod : mt % 8 = mt := Nat.mod_eq_of_lt hmt
    have h7range : mt = 7 → val < 24 ∨ (32 ≤ val ∧ val < 256) := by
      intro hm7
      subst hm7
      unfold cborHeadArgValid at harg
      simp at harg
      rcases harg with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2⟩
    unfold cborHeadBytes
    dsimp only
    by_cases h24 : val < 24
    · have hlt : mt * 32 + val < 256 := by omega
      have hmod256 : (mt * 32 + val) % 256 = mt * 32 + val := Nat.mod_eq_of_lt hlt
      simp [h24, hmt_mod, cborDecodeHead, hmod256,
        show (mt * 32 + val) / 32 = mt by omega,
        show (mt * 32 + val) % 32 = val by omega]
    · by_cases h256 : val < 0x100
      · have hlt : mt * 32 + 24 < 256 := by omega
        have hmod256 : (mt * 32 + 24) % 256 = mt * 32 + 24 := Nat.mod_eq_of_lt hlt
        have hlen1 : (beBytesNat 1 val).length = 1 := beBytesNat_length 1 val
        obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 1 val) rest 1 hlen1
        have hdec : decodeBeNat (beBytesNat 1 val) = val := by
          rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
        have hmin_ok : ¬ (val < if (mt == 7) = true then 32 else 24) := by
          by_cases hm : mt = 7
          · simp only [hm, beq_self_eq_true, ↓reduceIte]
            rcases h7range hm with h | ⟨hlo, _⟩
            · exact absurd h h24
            · exact Nat.not_lt.mpr hlo
          · have hbeq : (mt == 7) = false := beq_false_of_ne hm
            simp [hbeq, h24]
        simp [h24, h256, hmt_mod, cborDecodeHead, hmod256,
          show (mt * 32 + 24) / 32 = mt by omega,
          show (mt * 32 + 24) % 32 = 24 by omega,
          cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen1]
        simpa using Nat.not_lt.mp hmin_ok
      · have h7n : (mt == 7) = false := by
          refine beq_false_of_ne ?_
          intro hm7
          rcases h7range hm7 with h | ⟨_, hhi⟩ <;> omega
        by_cases h64k : val < 0x10000
        · have hlt : mt * 32 + 25 < 256 := by omega
          have hmod256 : (mt * 32 + 25) % 256 = mt * 32 + 25 := Nat.mod_eq_of_lt hlt
          have hlen2 : (beBytesNat 2 val).length = 2 := beBytesNat_length 2 val
          obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 2 val) rest 2 hlen2
          have hdec : decodeBeNat (beBytesNat 2 val) = val := by
            rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
          simp [h24, h256, h64k, hmt_mod, cborDecodeHead, hmod256, h7n,
            show (mt * 32 + 25) / 32 = mt by omega,
            show (mt * 32 + 25) % 32 = 25 by omega,
            cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen2]
        · by_cases h4g : val < 0x100000000
          · have hlt : mt * 32 + 26 < 256 := by omega
            have hmod256 : (mt * 32 + 26) % 256 = mt * 32 + 26 := Nat.mod_eq_of_lt hlt
            have hlen4 : (beBytesNat 4 val).length = 4 := beBytesNat_length 4 val
            obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 4 val) rest 4 hlen4
            have hdec : decodeBeNat (beBytesNat 4 val) = val := by
              rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
            simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeHead, hmod256, h7n,
              show (mt * 32 + 26) / 32 = mt by omega,
              show (mt * 32 + 26) % 32 = 26 by omega,
              cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen4]
          · have hlt : mt * 32 + 27 < 256 := by omega
            have hmod256 : (mt * 32 + 27) % 256 = mt * 32 + 27 := Nat.mod_eq_of_lt hlt
            have hlen8 : (beBytesNat 8 val).length = 8 := beBytesNat_length 8 val
            obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 8 val) rest 8 hlen8
            have hdec : decodeBeNat (beBytesNat 8 val) = val := by
              rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
            simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeHead, hmod256, h7n,
              show (mt * 32 + 27) / 32 = mt by omega,
              show (mt * 32 + 27) % 32 = 27 by omega,
              cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen8]
  · simp [hvalid] at henc

theorem cborDecodeBytes_cborEncodeBytes {isText : Bool} {bs enc : List UInt8}
    (henc : cborEncodeBytes isText bs = some enc) :
    cborDecodeBytes (if isText then 3 else 2) enc = some bs := by
  unfold cborEncodeBytes at henc
  split at henc
  · contradiction
  · rename_i htxt
    split at henc
    · cases henc
      rename_i hlen
      have hv : cborHeadArgValid (if isText then 3 else 2) bs.length = true := by
        cases isText <;> simp [cborHeadArgValid]
      have hh : cborEncodeHead (if isText then 3 else 2) bs.length =
          some (cborHeadBytes (if isText then 3 else 2) bs.length) := by
        simp [cborEncodeHead, hv, hlen]
      have hdec := cborDecodeHead_cborEncodeHead (rest := bs) hh
      unfold cborDecodeBytes
      cases isText <;> simp_all
    · contradiction

private theorem cborHead_of_bounds (m a v : Nat) (ib : UInt8)
    (hm : m < 8) (ha_lo : 24 ≤ a) (ha_hi : a ≤ 27)
    (hib : UInt8.ofNat (m * 32 + a) = ib)
    (hmin : cborArgMin a ≤ v) (hmax : v < 256 ^ cborArgBytes a) :
    cborHeadLen v = cborArgBytes a + 1 ∧
      cborHeadBytes m v = ib :: beBytesNat (cborArgBytes a) v := by
  have hm_mod : m % 8 = m := Nat.mod_eq_of_lt hm
  have ha_cases : a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 := by omega
  rcases ha_cases with rfl | rfl | rfl | rfl
  · have hv24 : ¬ v < 24 := by simp [cborArgMin] at hmin; omega
    have hv256 : v < 0x100 := by simp [cborArgBytes] at hmax; omega
    simp [cborHeadLen, cborHeadBytes, cborArgBytes, hm_mod, hv24, hv256, hib]
  · have hv256 : 256 ≤ v := by simp [cborArgMin] at hmin; exact hmin
    have hv64k : v < 0x10000 := by simp [cborArgBytes] at hmax; exact hmax
    simp [cborHeadLen, cborHeadBytes, cborArgBytes, hm_mod,
      show ¬ v < 24 by omega, show ¬ v < 0x100 by omega, hv64k, hib]
  · have hv64k : 65536 ≤ v := by simp [cborArgMin] at hmin; exact hmin
    have hv4g : v < 0x100000000 := by simp [cborArgBytes] at hmax; exact hmax
    simp [cborHeadLen, cborHeadBytes, cborArgBytes, hm_mod,
      show ¬ v < 24 by omega, show ¬ v < 0x100 by omega,
      show ¬ v < 0x10000 by omega, hv4g, hib]
  · have hv4g : 4294967296 ≤ v := by simp [cborArgMin] at hmin; exact hmin
    simp [cborHeadLen, cborHeadBytes, cborArgBytes, hm_mod,
      show ¬ v < 24 by omega, show ¬ v < 0x100 by omega,
      show ¬ v < 0x10000 by omega, show ¬ v < 0x100000000 by omega, hib]

theorem cborDecodeHead_head_canonical {bs : List UInt8} {mt val : Nat} {rest : List UInt8}
    (h : cborDecodeHead bs = some (mt, val, rest)) :
    cborEncodeHead mt val = some (bs.take (cborHeadLen val)) ∧
      bs = bs.take (cborHeadLen val) ++ rest := by
  cases bs with
  | nil => simp [cborDecodeHead] at h
  | cons ib tl =>
      have hib : ib.toNat < 256 := ib.toFin.isLt
      let m := ib.toNat / 32
      let a := ib.toNat % 32
      have hm : m < 8 := by omega
      have hmod_m : m % 8 = m := Nat.mod_eq_of_lt hm
      have hdecomp : m * 32 + a = ib.toNat := by omega
      have hof : UInt8.ofNat (m * 32 + a) = ib := by
        rw [hdecomp]; exact UInt8.ofNat_toNat
      change (if a < 24 then some (m, a, tl)
        else if (m == 7 && a != 24) = true then none
        else if a ≤ 27 then
          if tl.length < cborArgBytes a then none
          else if decodeBeNat (tl.take (cborArgBytes a)) <
              (if (m == 7) = true then 32 else cborArgMin a) then none
          else some (m, decodeBeNat (tl.take (cborArgBytes a)), tl.drop (cborArgBytes a))
        else none) = some (mt, val, rest) at h
      by_cases ha24 : a < 24
      · simp only [ite_eq_left ha24, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hmt, hval, hrest⟩
        subst mt val rest
        have hvalid : cborHeadArgValid m a = true := by
          unfold cborHeadArgValid
          by_cases hm7 : m < 7
          · simp [hm7]
          · have hm_eq : m = 7 := by omega
            simp [hm_eq, ha24]
        have hval_lt : a < 0x10000000000000000 := by omega
        have hlen : cborHeadLen a = 1 := by simp [cborHeadLen, ha24]
        refine ⟨?_, ?_⟩
        · simp [cborEncodeHead, hvalid, hval_lt, cborHeadBytes, ha24, hmod_m, hlen, hof]
        · simp [hlen]
      · rw [ite_eq_right ha24] at h
        by_cases hm7 : (m == 7 && a != 24) = true
        · rw [ite_eq_left hm7] at h; cases h
        · rw [ite_eq_right hm7] at h
          by_cases ha27 : a ≤ 27
          · rw [ite_eq_left ha27] at h
            by_cases hshort : tl.length < cborArgBytes a
            · rw [ite_eq_left hshort] at h; cases h
            · rw [ite_eq_right hshort] at h
              by_cases hlow : decodeBeNat (tl.take (cborArgBytes a)) <
                  (if (m == 7) = true then 32 else cborArgMin a)
              · rw [ite_eq_left hlow] at h; cases h
              · rw [ite_eq_right hlow] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨hmt, hval, hrest⟩
                subst mt val rest
                let k := cborArgBytes a
                let v := decodeBeNat (tl.take k)
                have htl_ge : k ≤ tl.length := Nat.not_lt.mp hshort
                have htake_len : (tl.take k).length = k := List.length_take_of_le htl_ge
                have hv_lt : v < 256 ^ k := by
                  simpa [v, htake_len] using decodeBeNat_lt (tl.take k)
                have hbe : beBytesNat k v = tl.take k := by
                  simpa [v, htake_len] using beBytesNat_decodeBeNat (tl.take k)
                have hmt_arg : cborHeadArgValid m v = true := by
                  unfold cborHeadArgValid
                  by_cases hm_lt7 : m < 7
                  · simp [hm_lt7]
                  · have hm_eq7 : m = 7 := by omega
                    have ha_eq24 : a = 24 := by
                      have hsub := hm7
                      simp [hm_eq7] at hsub
                      exact hsub
                    have hk1 : k = 1 := by simp [k, cborArgBytes, ha_eq24]
                    have hb_lt : v < 256 := by simpa [hk1] using hv_lt
                    simp [hm_eq7]
                    right
                    exact ⟨by simpa [hm_eq7] using Nat.not_lt.mp hlow, hb_lt⟩
                have hmin_ge : cborArgMin a ≤ v := by
                  by_cases hm_eq7 : (m == 7) = true
                  · have hm7n : m = 7 := (Nat.beq_eq_true_eq m 7).mp hm_eq7
                    have ha_eq24 : a = 24 := by
                      have hsub := hm7
                      simp [hm7n] at hsub
                      exact hsub
                    have hv32 : 32 ≤ v := by simpa [hm_eq7] using Nat.not_lt.mp hlow
                    simp [cborArgMin, ha_eq24]; omega
                  · simp only [hm_eq7, Bool.false_eq_true, ↓reduceIte] at hlow
                    exact Nat.not_lt.mp hlow
                obtain ⟨hlen, hbytes⟩ :=
                  cborHead_of_bounds m a v ib hm (Nat.not_lt.mp ha24) ha27 hof hmin_ge hv_lt
                have hlt64 : v < 0x10000000000000000 := by
                  have ha_cases : a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 := by omega
                  dsimp only [k] at hv_lt
                  rcases ha_cases with h24 | h25 | h26 | h27
                  · rw [h24] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (by decide)
                  · rw [h25] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (by decide)
                  · rw [h26] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (by decide)
                  · rw [h27] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (by decide)
                have hcond : (cborHeadArgValid m v && decide (v < 0x10000000000000000)) = true := by
                  simp [hmt_arg, hlt64]
                refine ⟨?_, ?_⟩
                · unfold cborEncodeHead
                  rw [ite_eq_left hcond, hbytes, hbe, hlen]
                  rfl
                · rw [hlen]
                  simp only [List.take_succ_cons, List.cons_append]
                  congr 1
                  exact (List.take_append_drop k tl).symm
          · rw [ite_eq_right ha27] at h; cases h

theorem cborEncodeHead_inj {mt1 v1 mt2 v2 : Nat} {hdr : List UInt8}
    (h1 : cborEncodeHead mt1 v1 = some hdr)
    (h2 : cborEncodeHead mt2 v2 = some hdr) :
    mt1 = mt2 ∧ v1 = v2 := by
  have d1 := cborDecodeHead_cborEncodeHead (rest := []) h1
  have d2 := cborDecodeHead_cborEncodeHead (rest := []) h2
  rw [d1] at d2
  cases d2
  exact ⟨rfl, rfl⟩

theorem cborDecodeHead_rejects_indef {ib : UInt8} {rest : List UInt8}
    (hai : 28 ≤ ib.toNat % 32) :
    cborDecodeHead (ib :: rest) = none := by
  unfold cborDecodeHead
  dsimp only
  simp [show ¬ (ib.toNat % 32 < 24) by omega,
        show ¬ (ib.toNat % 32 ≤ 27) by omega]

theorem cborDecodeHead_rejects_overlong {mt ai : Nat} {arg rest : List UInt8}
    (hmt : mt < 7) (hai_lo : 24 ≤ ai) (hai_hi : ai ≤ 27)
    (hlen : arg.length = cborArgBytes ai)
    (hover : decodeBeNat arg < cborArgMin ai) :
    cborDecodeHead (UInt8.ofNat (mt * 32 + ai) :: (arg ++ rest)) = none := by
  have hlt : mt * 32 + ai < 256 := by omega
  have hmod256 : (mt * 32 + ai) % 256 = mt * 32 + ai := Nat.mod_eq_of_lt hlt
  have hm7 : (mt == 7) = false := beq_false_of_ne (by omega)
  have htake : (arg ++ rest).take (cborArgBytes ai) = arg := by
    rw [← hlen]; exact List.take_left
  have hlen_ok : ¬ (arg ++ rest).length < cborArgBytes ai := by
    rw [List.length_append, hlen]; omega
  unfold cborDecodeHead
  dsimp only
  simp [hmod256,
    show (mt * 32 + ai) / 32 = mt by omega,
    show (mt * 32 + ai) % 32 = ai by omega,
    hm7, htake, show ¬ ai < 24 by omega, hai_hi, hover]

private theorem sliceRange_drop1 (a : UInt8) (xs : List UInt8) (hi : Nat) :
    sliceRange (a :: xs) 1 hi = xs.take (hi - 1) := rfl

theorem cborDecodeDetHeadAt_cborHeadBytes {mt val : Nat} {rest : List UInt8}
    (hmt : mt < 7) (hval : val < 0x10000000000000000) :
    cborDecodeDetHeadAt (cborHeadBytes mt val ++ rest) 0 =
      some (mt, val, cborHeadLen val) := by
  have hmt_mod : mt % 8 = mt := Nat.mod_eq_of_lt (Nat.lt_trans hmt (by decide))
  have h7n : (mt == 7) = false := beq_false_of_ne (by omega)
  unfold cborHeadBytes cborHeadLen
  dsimp only
  by_cases h24 : val < 24
  · have hlt : mt * 32 + val < 256 := by omega
    have hmod256 : (mt * 32 + val) % 256 = mt * 32 + val := Nat.mod_eq_of_lt hlt
    simp [h24, hmt_mod, cborDecodeDetHeadAt, hmod256,
      show (mt * 32 + val) / 32 = mt by omega,
      show (mt * 32 + val) % 32 = val by omega]
  · by_cases h256 : val < 0x100
    · have hlt : mt * 32 + 24 < 256 := by omega
      have hmod256 : (mt * 32 + 24) % 256 = mt * 32 + 24 := Nat.mod_eq_of_lt hlt
      have hlen1 : (beBytesNat 1 val).length = 1 := beBytesNat_length 1 val
      have hdec : decodeBeNat (beBytesNat 1 val) = val := by
        rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
      simp [h24, h256, hmt_mod, cborDecodeDetHeadAt, hmod256, sliceRange_drop1,
        show (mt * 32 + 24) / 32 = mt by omega,
        show (mt * 32 + 24) % 32 = 24 by omega,
        cborArgBytes, cborArgMin, hlen1, List.take_left', hdec, h7n]
    · by_cases h64k : val < 0x10000
      · have hlt : mt * 32 + 25 < 256 := by omega
        have hmod256 : (mt * 32 + 25) % 256 = mt * 32 + 25 := Nat.mod_eq_of_lt hlt
        have hlen2 : (beBytesNat 2 val).length = 2 := beBytesNat_length 2 val
        have hdec : decodeBeNat (beBytesNat 2 val) = val := by
          rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
        simp [h24, h256, h64k, hmt_mod, cborDecodeDetHeadAt, hmod256, sliceRange_drop1,
          show (mt * 32 + 25) / 32 = mt by omega,
          show (mt * 32 + 25) % 32 = 25 by omega,
          cborArgBytes, cborArgMin, hlen2, List.take_left', hdec, h7n]
      · by_cases h4g : val < 0x100000000
        · have hlt : mt * 32 + 26 < 256 := by omega
          have hmod256 : (mt * 32 + 26) % 256 = mt * 32 + 26 := Nat.mod_eq_of_lt hlt
          have hlen4 : (beBytesNat 4 val).length = 4 := beBytesNat_length 4 val
          have hdec : decodeBeNat (beBytesNat 4 val) = val := by
            rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
          simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeDetHeadAt, hmod256, sliceRange_drop1,
            show (mt * 32 + 26) / 32 = mt by omega,
            show (mt * 32 + 26) % 32 = 26 by omega,
            cborArgBytes, cborArgMin, hlen4, List.take_left', hdec, h7n]
        · have hlt : mt * 32 + 27 < 256 := by omega
          have hmod256 : (mt * 32 + 27) % 256 = mt * 32 + 27 := Nat.mod_eq_of_lt hlt
          have hlen8 : (beBytesNat 8 val).length = 8 := beBytesNat_length 8 val
          have hdec : decodeBeNat (beBytesNat 8 val) = val := by
            rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt (by omega)
          simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeDetHeadAt, hmod256, sliceRange_drop1,
            show (mt * 32 + 27) / 32 = mt by omega,
            show (mt * 32 + 27) % 32 = 27 by omega,
            cborArgBytes, cborArgMin, hlen8, List.take_left', hdec, h7n]

theorem cborValidDet_cborEncodeBytes {isText : Bool} {bs enc : List UInt8}
    (henc : cborEncodeBytes isText bs = some enc) :
    cborValidDet enc = true := by
  unfold cborEncodeBytes at henc
  by_cases htxt : (isText && !validUtf8 bs) = true
  · rw [ite_eq_left htxt] at henc; cases henc
  · rw [ite_eq_right htxt] at henc
    by_cases hlen : bs.length < 0x10000000000000000
    · rw [ite_eq_left hlen] at henc
      cases henc
      let mt := if isText then 3 else 2
      have hmt : mt < 7 := by cases isText <;> decide
      let hdr := cborHeadBytes mt bs.length
      have hhdr_len : hdr.length = cborHeadLen bs.length := cborHeadBytes_length mt bs.length
      have hh : cborDecodeDetHeadAt (hdr ++ bs) 0 = some (mt, bs.length, hdr.length) := by
        simpa [hdr, hhdr_len] using
          cborDecodeDetHeadAt_cborHeadBytes (mt := mt) (val := bs.length) (rest := bs) hmt hlen
      have hhead_pos : 0 < cborHeadLen bs.length := by
        unfold cborHeadLen
        by_cases h1 : bs.length < 24
        · simp [h1]
        · by_cases h2 : bs.length < 0x100
          · simp [h1, h2]
          · by_cases h3 : bs.length < 0x10000
            · simp [h1, h2, h3]
            · by_cases h4 : bs.length < 0x100000000 <;> simp [h1, h2, h3, h4]
      have hlen_pos : 0 < (hdr ++ bs).length := by simp [hhdr_len]; omega
      have hne : (hdr ++ bs).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (by intro h0; rw [h0] at hlen_pos; simp at hlen_pos)
      have hsl : sliceRange (hdr ++ bs) hdr.length (hdr.length + bs.length) = bs := by
        simp [sliceRange]
      unfold cborValidDet cborValidDetDepth
      rw [show cborHeadBytes (if isText = true then 3 else 2) bs.length = hdr from rfl, hne]
      rw [Bool.not_false, Bool.true_and]
      cases hN : (hdr ++ bs).length with
      | zero => simp [hN] at hlen_pos
      | succ m =>
          simp only [cborRunDet, cborStepDet, hh]
          cases isText
          · simp [mt, cborPopFrames, List.length_append]
          · simp only [mt]
            have hutf : validUtf8 bs = true := by
              have hsub := htxt
              cases hv : validUtf8 bs
              · simp [hv] at hsub
              · rfl
            simp [hsl, hutf, cborPopFrames, List.length_append]
    · rw [ite_eq_right hlen] at henc; cases henc

theorem cborLexLt_irrefl (xs : List UInt8) : cborLexLt xs xs = false := by
  induction xs with
  | nil => simp [cborLexLt]
  | cons x xs ih => simp [cborLexLt, ih]

theorem cborLexLt_asymm {xs ys : List UInt8} (h : cborLexLt xs ys = true) :
    cborLexLt ys xs = false := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [cborLexLt] at h
      | cons y ys => simp [cborLexLt]
  | cons x xs ih =>
      cases ys with
      | nil => simp [cborLexLt] at h
      | cons y ys =>
          simp only [cborLexLt] at h ⊢
          by_cases hxy : x < y
          · have hyx : ¬ (y < x) := Nat.not_lt_of_gt hxy
            have hgt : y > x := hxy
            simp [hyx, hgt]
          · by_cases hgt : x > y
            · simp [hxy, hgt] at h
            · have hxy' : ¬ x.toNat < y.toNat := fun h => hxy (UInt8.lt_iff_toNat_lt.mpr h)
              have hgt' : ¬ y.toNat < x.toNat := fun h => hgt (UInt8.lt_iff_toNat_lt.mpr h)
              have hto : x.toNat = y.toNat := by omega
              have heq : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hto)
              subst heq
              simp [hxy] at h ⊢
              exact ih h

theorem cborLexLt_trans {xs ys zs : List UInt8}
    (h1 : cborLexLt xs ys = true) (h2 : cborLexLt ys zs = true) :
    cborLexLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil => simp [cborLexLt] at h1
      | cons _ _ =>
          cases zs with
          | nil => simp [cborLexLt] at h2
          | cons _ _ => simp [cborLexLt]
  | cons x xs ih =>
      cases ys with
      | nil => simp [cborLexLt] at h1
      | cons y ys =>
          cases zs with
          | nil => simp [cborLexLt] at h2
          | cons z zs =>
              simp only [cborLexLt] at h1 h2 ⊢
              by_cases hxy : x < y
              · have hxyn : x.toNat < y.toNat := UInt8.lt_iff_toNat_lt.mp hxy
                by_cases hyz : y < z
                · have hyzn : y.toNat < z.toNat := UInt8.lt_iff_toNat_lt.mp hyz
                  have hxz : x < z := UInt8.lt_iff_toNat_lt.mpr (by omega)
                  simp [hxz]
                · by_cases hyzg : y > z
                  · simp [hyz, hyzg] at h2
                  · have hyzn : ¬ y.toNat < z.toNat := fun h => hyz (UInt8.lt_iff_toNat_lt.mpr h)
                    have hyzgn : ¬ z.toNat < y.toNat := fun h => hyzg (UInt8.lt_iff_toNat_lt.mpr h)
                    have hxz : x < z := UInt8.lt_iff_toNat_lt.mpr (by omega)
                    simp [hxz]
              · by_cases hxyg : x > y
                · simp [hxy, hxyg] at h1
                · have hxy_eq : x = y := by
                    have h1n : ¬ x.toNat < y.toNat := fun h => hxy (UInt8.lt_iff_toNat_lt.mpr h)
                    have h2n : ¬ y.toNat < x.toNat := fun h => hxyg (UInt8.lt_iff_toNat_lt.mpr h)
                    have hto : x.toNat = y.toNat := by omega
                    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hto)
                  subst hxy_eq
                  by_cases hxz : x < z
                  · simp [hxz]
                  · by_cases hxzg : x > z
                    · simp [hxz, hxzg] at h2
                    · simp [hxy] at h1
                      simp [hxz, hxzg] at h2 ⊢
                      exact ih h1 h2

theorem cborPopFrames_rejects_dup_or_unsorted (bs : List UInt8) (pos : Nat)
    (fr : CborFrame) (rest : List CborFrame)
    (hkind : fr.kind = cborFrmMapKeyNext)
    (hbad : cborLexLt (sliceRange bs fr.prevStart fr.prevEnd)
      (sliceRange bs fr.curStart pos) = false) :
    cborPopFrames bs pos (fr :: rest) = none := by
  simp [cborPopFrames, hkind, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hbad]

theorem bv64_shl_926 (exp : BitVec 64) :
    BitVec.ofNat 64 1 <<< ((2 ^ 64 - exp.toNat + 926) % 2 ^ 64 % 64) =
      (1 <<< ((926 : UInt64) - UInt64.ofBitVec exp) : UInt64).toBitVec := by
  have h1 : (1 <<< ((926 : UInt64) - UInt64.ofBitVec exp) : UInt64).toBitVec =
      BitVec.ofNat 64 1 <<< ((926#64 - exp) % 64#64).toNat := rfl
  rw [h1, BitVec.toNat_umod, BitVec.toNat_sub]
  simp

theorem cborF64Canonical_lo_band {fbits : BitVec 64}
    (h1 : ¬ 9218868437227405312 < (fbits &&& 9223372036854775807#64).toNat)
    (h2 : (fbits &&& 9223372036854775807#64) ≠ 0#64)
    (h3 : (fbits &&& 9223372036854775807#64) ≠ 9218868437227405312#64)
    (h4 : ¬ ((fbits &&& 9223372036854775807#64) >>> 52).toNat < 874)
    (_h5 : ¬ 1150 < ((fbits &&& 9223372036854775807#64) >>> 52).toNat)
    (h6 : ¬ 897 ≤ ((fbits &&& 9223372036854775807#64) >>> 52).toNat) :
    cborF64Canonical ⟨fbits⟩ =
      ((fbits &&& 0x7fffffffffffffff#64 &&& 0x000fffffffffffff#64) &&&
        ((BitVec.ofNat 64 1 <<<
          ((2 ^ 64 - ((fbits &&& 0x7fffffffffffffff#64) >>> 52).toNat + 926) % 2 ^ 64 % 64)) -
          1#64) != 0#64) := by
  unfold cborF64Canonical
  dsimp only
  have hu_le : ¬ (UInt64.ofBitVec (fbits &&& 9223372036854775807#64) >
      (9218868437227405312 : UInt64)) := by
    intro hlt
    have hlt' : (9218868437227405312 : UInt64).toNat < (fbits &&& 9223372036854775807#64).toNat :=
      hlt
    have hnat : (9218868437227405312 : UInt64).toNat = 9218868437227405312 := by decide
    omega
  have hu_ne0 : ((UInt64.ofBitVec (fbits &&& 9223372036854775807#64) == 0) ||
      (UInt64.ofBitVec (fbits &&& 9223372036854775807#64) == 9218868437227405312)) = false := by
    rw [Bool.or_eq_false_iff]
    refine ⟨beq_false_of_ne (fun h => h2 (congrArg UInt64.toBitVec h)),
      beq_false_of_ne (fun h => h3 (congrArg UInt64.toBitVec h))⟩
  have hexp_ge : (874 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) := by
    simpa [UInt64.le_iff_toBitVec_le, BitVec.le_def] using h4
  have hexp_lt :
      ¬ (897 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) := by
    simpa [UInt64.le_iff_toBitVec_le, BitVec.le_def] using h6
  have hexp_le : UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) ≤ (896 : UInt64) := by
    rw [UInt64.le_iff_toBitVec_le, BitVec.le_def]
    simp only [UInt64.toBitVec_ofNat, BitVec.toNat_ofNat] at *
    omega
  have hexp_sh :
      UInt64.ofBitVec (fbits &&& 9223372036854775807#64) >>> 52 =
        UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) := by
    apply UInt64.toBitVec_inj.mp; simp
  have hf :
      (decide ((897 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52)) &&
        decide (UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) ≤ (1150 : UInt64))) =
        false := by
    rw [decide_eq_false hexp_lt, Bool.false_and]
  have ht :
      (decide ((874 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52)) &&
        decide (UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) ≤ (896 : UInt64))) =
        true := by
    rw [decide_eq_true hexp_ge, decide_eq_true hexp_le, Bool.true_and]
  rw [show ({ toBitVec := fbits } &&& 9223372036854775807 : UInt64) =
      UInt64.ofBitVec (fbits &&& 9223372036854775807#64) from rfl, hexp_sh]
  simp only [hu_le, hu_ne0, hf, ht, Bool.false_eq_true, ↓reduceIte]
  have heq :
      (UInt64.ofBitVec (fbits &&& 9223372036854775807#64) &&& (4503599627370495 : UInt64) &&&
        ((1 : UInt64) <<<
          ((926 : UInt64) - UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52)) - 1) ≠
        0) =
      ((fbits &&& 0x7fffffffffffffff#64 &&& 0x000fffffffffffff#64 &&&
        (BitVec.ofNat 64 1 <<<
          ((2 ^ 64 - ((fbits &&& 0x7fffffffffffffff#64) >>> 52).toNat + 926) % 2 ^ 64 % 64) -
          1#64)) ≠ 0#64) := by
    apply propext
    constructor
    · intro h he; apply h; apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_sub, UInt64.toBitVec_ofNat, ← bv64_shl_926]
      exact he
    · intro h he; apply h; have := congrArg UInt64.toBitVec he; rw [bv64_shl_926]; exact this
  have h2b : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
  refine h2b _ _ ?_
  simp only [bne_iff_ne]
  rw [heq]

theorem decodeBeNatGo_lt_pow (acc : Nat) (xs : List UInt8) :
    decodeBeNatGo acc xs < (acc + 1) * 256 ^ xs.length := by
  induction xs generalizing acc with
  | nil => simp [decodeBeNatGo]
  | cons x xs ih =>
      simp only [decodeBeNatGo, List.length_cons, Nat.pow_succ]
      have hx : x.toNat < 256 := x.toNat_lt
      have h1 := ih (acc * 256 + x.toNat)
      have h2 : acc * 256 + x.toNat + 1 ≤ (acc + 1) * 256 := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 :
          (acc * 256 + x.toNat + 1) * 256 ^ xs.length ≤
            (acc + 1) * (256 ^ xs.length * 256) := by
        rw [Nat.mul_comm (256 ^ xs.length) 256, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h2
      exact Nat.lt_of_lt_of_le h1 h3

theorem decodeBeNat_lt_pow (xs : List UInt8) :
    decodeBeNat xs < 256 ^ xs.length := by
  unfold decodeBeNat
  simpa using decodeBeNatGo_lt_pow 0 xs

theorem bv64_getLsbD_of_lt_pow (b : BitVec 64) (i : Nat) (h : b.toNat < 2 ^ i) :
    b.getLsbD i = false :=
  Nat.testBit_lt_two_pow h

theorem bv64_shl8_or {v b : BitVec 64} (hv : v.toNat < 2 ^ 56) (hb : b.toNat < 256) :
    ((v <<< 8) ||| b).toNat = v.toNat * 256 + b.toNat := by
  have h1 : (v <<< 8) &&& b = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 8 ≤ i by omega]
    · have h8le : 8 ≤ i := by omega
      have hbi : b.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) h8le)
      rw [bv64_getLsbD_of_lt_pow b i hbi, Bool.and_false]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h1, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hm : (v.toNat <<< 8) % 2 ^ 64 = v.toNat * 256 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hlt : v.toNat * 256 + b.toNat < 2 ^ 64 := by omega
  rw [hm, Nat.mod_eq_of_lt hlt]

theorem sliceRange_len (src : List UInt8) (lo hi : Nat) (h1 : lo ≤ hi) (h2 : hi ≤ src.length) :
    (sliceRange src lo hi).length = hi - lo := by
  unfold sliceRange
  rw [List.length_take, List.length_drop]
  omega

theorem sliceRange_len_add (src : List UInt8) (lo len : Nat) (h : lo + len ≤ src.length) :
    (sliceRange src lo (lo + len)).length = len := by
  rw [sliceRange_len src lo (lo + len) (by omega) h]
  omega

theorem sliceRange_succ (src : List UInt8) (lo j : Nat) (h : lo + j < src.length) :
    sliceRange src lo (lo + (j + 1)) = sliceRange src lo (lo + j) ++ [src[lo + j]'h] := by
  unfold sliceRange
  have hd : src[lo + j]'h = (src.drop lo)[j]'(by simp; omega) := by simp
  have hsub : lo + (j + 1) - lo = j + 1 := by omega
  have hsub0 : lo + j - lo = j := by omega
  rw [hsub, hsub0, hd, List.take_add_one]
  simp

theorem sliceRange_self_empty (src : List UInt8) (lo : Nat) :
    sliceRange src lo lo = [] := by
  simp [sliceRange]

theorem sliceRange_take_prefix (src : List UInt8) (n lo hi : Nat) (h : hi ≤ n) :
    sliceRange (src.take n) lo hi = sliceRange src lo hi := by
  unfold sliceRange
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem list_take_slice_append_step (dst src : List UInt8) (dstOff srcOff i : Nat)
    (hsrc : srcOff + i < src.length) (hdst : dstOff + i < dst.length) :
    ((dst.take dstOff ++ sliceRange src srcOff (srcOff + i) ++
        dst.drop (dstOff + i)).set (dstOff + i) src[srcOff + i]) =
      dst.take dstOff ++ sliceRange src srcOff (srcOff + (i + 1)) ++
        dst.drop (dstOff + (i + 1)) := by
  have hslen : (sliceRange src srcOff (srcOff + i)).length = i :=
    sliceRange_len_add src srcOff i (by omega)
  have h1len : (dst.take dstOff ++ sliceRange src srcOff (srcOff + i)).length = dstOff + i := by
    rw [List.length_append, List.length_take, hslen]; omega
  rw [List.set_append_right _ _ (by omega), h1len, Nat.sub_self]
  have hd : dst.drop (dstOff + i) = dst[dstOff + i] :: dst.drop (dstOff + i + 1) :=
    List.drop_eq_getElem_cons hdst
  rw [hd, List.set_cons_zero, sliceRange_succ src srcOff i hsrc]
  simp only [List.append_assoc, List.cons_append]
  rfl

theorem u8_bv64_eq_ofNat {mt val : BitVec 64}
    (hmt : mt.toNat < 8) (hval : val.toNat < 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 (mt <<< 5 ||| val)) =
      UInt8.ofNat (mt.toNat * 32 + val.toNat) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have h1 : (mt <<< 5) &&& val = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h5 : i < 5
    · rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 5 ≤ i by omega]
    · have h5le : 5 ≤ i := by omega
      have hv : val.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (by decide : 0 < 2) h5le)
      rw [bv64_getLsbD_of_lt_pow val i hv, Bool.and_false]
  have hadd : mt <<< 5 ||| val = mt <<< 5 + val :=
    (BitVec.add_eq_or_of_and_eq_zero _ _ h1).symm
  have h2 := congrArg BitVec.toNat hadd
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h2
  have hlt : mt.toNat * 32 + val.toNat < 256 := by omega
  have hsh : mt.toNat * 32 % 2 ^ 64 = mt.toNat * 32 := Nat.mod_eq_of_lt (by omega)
  rw [hsh] at h2
  have hsum : mt.toNat * 32 + val.toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hsum] at h2
  simp only [BitVec.toNat_setWidth]
  rw [h2]
  simp

theorem u8_ofNat_mod256 (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp

theorem beBytesNat_len1 (v : Nat) :
    beBytesNat 1 v = [UInt8.ofNat v] := by
  simp [beBytesNat, u8_ofNat_mod256]

theorem beBytesNat_len2 {v : Nat} (_hv : v < 65536) :
    beBytesNat 2 v = [UInt8.ofNat (v / 256), UInt8.ofNat v] := by
  simp only [beBytesNat, Nat.pow_one, Nat.pow_zero, Nat.div_one, List.cons.injEq, and_true]
  constructor
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; try omega
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

theorem beBytesNat_len4 {v : Nat} (_hv : v < 4294967296) :
    beBytesNat 4 v =
      [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536),
       UInt8.ofNat (v / 256), UInt8.ofNat v] := by
  simp only [beBytesNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; try omega)

theorem beBytesNat_len8 (v : Nat) :
    beBytesNat 8 v =
      [UInt8.ofNat (v / 2 ^ 56), UInt8.ofNat (v / 2 ^ 48),
       UInt8.ofNat (v / 2 ^ 40), UInt8.ofNat (v / 2 ^ 32),
       UInt8.ofNat (v / 2 ^ 24), UInt8.ofNat (v / 2 ^ 16),
       UInt8.ofNat (v / 2 ^ 8), UInt8.ofNat v] := by
  simp only [beBytesNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp; try omega)

theorem decodeBeNat_snoc (xs : List UInt8) (b : UInt8) :
    decodeBeNat (xs ++ [b]) = decodeBeNat xs * 256 + b.toNat := by
  have hgo : ∀ acc xs, decodeBeNatGo acc (xs ++ [b]) = decodeBeNatGo acc xs * 256 + b.toNat := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => simp only [List.cons_append, decodeBeNatGo, ih]
  exact hgo 0 xs

@[expose] def c0ByteClsRaw (b : BitVec 64) : BitVec 64 :=
  (13133678630146146304#64 >>> ((b >>> (4 : Nat) <<< (2 : Nat)).toNat % 64) &&& 15#64) +
    BitVec.ofNat 64 (b >>> (1 : Nat) == 96#64).toNat * 7#64 -
    BitVec.ofNat 64 (b == 224#64).toNat +
    BitVec.ofNat 64 (b == 237#64).toNat -
    BitVec.ofNat 64 (b == 240#64).toNat * 3#64 -
    BitVec.ofNat 64 ((b - 241#64).ult 3#64).toNat * 2#64 -
    BitVec.ofNat 64 (b == 244#64).toNat

private theorem c0ByteClsRaw_fin (hi lo : Fin 16) :
    c0ByteClsRaw (BitVec.ofNat 64 (16 * hi.val + lo.val)) =
      c0Utf8ByteClass (BitVec.ofNat 64 (16 * hi.val + lo.val)) := by
  decide +revert

theorem c0ByteClsRaw_eq (b : BitVec 64) (hb : b.toNat < 256) :
    c0ByteClsRaw b = c0Utf8ByteClass b := by
  have hsplit : b = BitVec.ofNat 64 (16 * (b.toNat / 16) + b.toNat % 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hsplit]
  exact c0ByteClsRaw_fin ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩

@[expose] def c0StepRaw (st cls : BitVec 64) : BitVec 64 :=
  let s0Next := 26896482046224#64 >>> ((cls <<< (2 : Nat)).toNat % 64) &&& 15#64
  let isc := BitVec.ofNat 64 ((cls - 1#64).ult 3#64).toNat
  let cmask := 1#64 <<< ((cls &&& 3#64).toNat % 64) >>> (1 : Nat) * isc
  let ok := BitVec.ofNat 64 ((33148864#64 >>> ((st * 3#64).toNat % 64) &&& cmask) != 0#64).toNat
  let validNext := 13742776336#64 >>> ((st <<< (2 : Nat)).toNat % 64) &&& 3#64
  let non0Next := 1#64 ^^^ ok * (validNext ^^^ 1#64)
  let is0 := BitVec.ofNat 64 (st == 0#64).toNat
  is0 * s0Next + (1#64 - is0) * non0Next

private theorem c0StepRaw_fin (s : Fin 9) (c : Fin 12) :
    c0StepRaw (BitVec.ofNat 64 s.val) (BitVec.ofNat 64 c.val) =
      c0Utf8DfaStep (BitVec.ofNat 64 s.val) (BitVec.ofNat 64 c.val) := by
  decide +revert

theorem c0StepRaw_eq {st cls : BitVec 64} (hst : st.toNat < 9) (hc : cls.toNat < 12) :
    c0StepRaw st cls = c0Utf8DfaStep st cls := by
  have hs : st = BitVec.ofNat 64 st.toNat := by simp
  have hcl : cls = BitVec.ofNat 64 cls.toNat := by simp
  rw [hs, hcl]
  exact c0StepRaw_fin ⟨st.toNat, hst⟩ ⟨cls.toNat, hc⟩

theorem take_add1_splice_zero (xs : List UInt8) (b : UInt8) :
    ([b] ++ xs).take 1 = [b] := rfl

theorem take_add1_splice (xs : List UInt8) (k : Nat) (b : UInt8) (hk : k ≤ xs.length) :
    (xs.take k ++ [b] ++ xs.drop (k + 1)).take (k + 1) = xs.take k ++ [b] := by
  have h1 : (xs.take k ++ [b]).length = k + 1 := by
    simp [List.length_take_of_le hk]
  exact List.take_left' h1

theorem splice_eq_set :
    ∀ (xs : List UInt8) (k : Nat) (b : UInt8), k < xs.length →
      xs.take k ++ [b] ++ xs.drop (k + 1) = xs.set k b
  | [], _, _, hk => by simp at hk
  | x :: xs, 0, b, _ => by simp
  | x :: xs, k + 1, b, hk => by
      simp only [List.length_cons] at hk
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.set_cons_succ]
      congr 1
      exact splice_eq_set xs k b (by omega)

theorem cborHeadArgValid_of_ne0 {mt val : BitVec 64}
    (h : ¬ (if cborHeadArgValid mt.toNat val.toNat = true then 1#64 else 0#64) =
      BitVec.ofNat 64 0) :
    cborHeadArgValid mt.toNat val.toNat = true ∧ mt.toNat < 8 := by
  have harg : cborHeadArgValid mt.toNat val.toNat = true := by
    by_cases hv : cborHeadArgValid mt.toNat val.toNat = true
    · exact hv
    · exfalso; apply h; simp [hv]
  have hmt8 : mt.toNat < 8 := by
    unfold cborHeadArgValid at harg
    rcases Bool.or_eq_true_iff.mp harg with h7 | h7
    · exact Nat.lt_of_lt_of_le (by simpa using h7) (by decide)
    · have : mt.toNat = 7 := by simp at h7; omega
      omega
  exact ⟨harg, hmt8⟩

theorem cborHeadLen_cases (v : Nat) :
    (v < 24 ∧ cborHeadLen v = 1) ∨
    (¬ v < 24 ∧ v < 256 ∧ cborHeadLen v = 2) ∨
    (¬ v < 24 ∧ ¬ v < 256 ∧ v < 65536 ∧ cborHeadLen v = 3) ∨
    (¬ v < 24 ∧ ¬ v < 256 ∧ ¬ v < 65536 ∧ v < 4294967296 ∧ cborHeadLen v = 5) ∨
    (¬ v < 24 ∧ ¬ v < 256 ∧ ¬ v < 65536 ∧ ¬ v < 4294967296 ∧ cborHeadLen v = 9) := by
  unfold cborHeadLen
  by_cases h1 : v < 24
  · exact Or.inl ⟨h1, by simp [h1]⟩
  · by_cases h2 : v < 256
    · exact Or.inr (Or.inl ⟨h1, h2, by simp [h1, h2]⟩)
    · by_cases h3 : v < 65536
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by simp [h1, h2, h3]⟩))
      · by_cases h4 : v < 4294967296
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, by simp [h1, h2, h3, h4]⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, by simp [h1, h2, h3, h4]⟩)))

theorem bv64_setWidth8_lt256 (x : BitVec 8) : (BitVec.setWidth 64 x).toNat < 256 := by
  rw [BitVec.toNat_setWidth]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt

theorem u8_bv64_div32 (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec >>> 5).toNat = b.toNat / 32 := by
  have hb := b.toNat_lt
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem nat_land_31 (k : Nat) : k &&& 31 = k % 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (32 : Nat) = 2 ^ 5 from rfl, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < 5
  · have : (31 : Nat).testBit i = true := by
      match i, hi with
      | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide | 4, _ => decide
    simp [this, hi]
  · have : (31 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
      have : 31 < 2 ^ 5 := by decide
      exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, hi]

theorem u8_bv64_mod32 (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat = b.toNat % 32 := by
  have hb : b.toNat < 256 := b.toNat_lt
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (by omega), show (31#64 : BitVec 64).toNat = 31 from rfl]
  exact nat_land_31 b.toNat

theorem u8_ofNat_bv64_setWidth (x : UInt8) :
    UInt8.ofNat (BitVec.setWidth 64 x.toBitVec).toNat = x := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]

theorem sliceRange_1_drop (src : List UInt8) (n k : Nat) (_h1 : n ≤ src.length)
    (h2 : k ≤ n - 1) :
    sliceRange src 1 (1 + k) = ((src.take n).drop 1).take k := by
  unfold sliceRange
  rw [List.drop_take, Nat.add_sub_cancel_left, List.take_take, Nat.min_eq_left (by omega)]

theorem cborHeadLen_of_ext {ai val : Nat} (hlo : 24 ≤ ai) (hhi : ai ≤ 27)
    (hmin : cborArgMin ai ≤ val) (hlt : val < 256 ^ cborArgBytes ai) :
    cborHeadLen val = 1 + cborArgBytes ai := by
  rcases (by omega : ai = 24 ∨ ai = 25 ∨ ai = 26 ∨ ai = 27) with rfl | rfl | rfl | rfl
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen; simp [show ¬ val < 24 by omega, show val < 256 by omega]
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen; simp [show ¬ val < 24 by omega, show ¬ val < 256 by omega,
      show val < 65536 by omega]
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen; simp [show ¬ val < 24 by omega, show ¬ val < 256 by omega,
      show ¬ val < 65536 by omega, show val < 4294967296 by omega]
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen; simp [show ¬ val < 24 by omega, show ¬ val < 256 by omega,
      show ¬ val < 65536 by omega, show ¬ val < 4294967296 by omega]

theorem cborArgBytes_eq_zero_of_c0 {ai : Nat} (h32 : ai < 32) (h24 : ¬ ai < 24)
    (h0 : ¬ (24 ≤ ai ∧ ai ≤ 27)) : cborArgBytes ai = 0 := by
  rcases (by omega : ai = 28 ∨ ai = 29 ∨ ai = 30 ∨ ai = 31) with rfl | rfl | rfl | rfl <;>
    simp [cborArgBytes]

theorem cborDecodeHead_extMin_none {mt ai : Nat} (hlo : 24 ≤ ai) (hhi : ai ≤ 27)
    (hmv : (if mt = 7 then if ai = 24 then 32#64 else 0xffffffffffffffff#64
            else BitVec.ofNat 64 (cborArgMin ai)) = 0xffffffffffffffff#64) :
    mt = 7 ∧ ai ≠ 24 := by
  by_cases h7 : mt = 7
  · refine ⟨h7, ?_⟩
    intro h24; simp [h7, h24] at hmv
  · exfalso
    rcases (by omega : ai = 24 ∨ ai = 25 ∨ ai = 26 ∨ ai = 27) with rfl | rfl | rfl | rfl <;>
      simp [h7, cborArgMin] at hmv

theorem utf8DfaRun_sink (xs : List UInt8) : utf8DfaRun 1 xs = 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      dsimp only [utf8DfaRun] at ih ⊢
      rw [List.foldl_cons, utf8DfaStep_1_sink]
      exact ih

theorem sliceRange_split (xs : List UInt8) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    sliceRange xs a c = sliceRange xs a b ++ sliceRange xs b c := by
  unfold sliceRange
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [h2, List.take_add, List.drop_drop, show a + (b - a) = b by omega]

@[expose] def cborFrameWords (fr : CborFrame) : List (BitVec 64) :=
  [BitVec.ofNat 64 fr.kind, BitVec.ofNat 64 fr.rem,
   BitVec.ofNat 64 fr.prevStart, BitVec.ofNat 64 fr.prevEnd, BitVec.ofNat 64 fr.curStart]

theorem cborFrameWords_length (fr : CborFrame) : (cborFrameWords fr).length = 5 := rfl

theorem flatMap_cborFrameWords_length (stk : List CborFrame) :
    (stk.flatMap cborFrameWords).length = 5 * stk.length := by
  induction stk with
  | nil => simp
  | cons fr rest ih =>
      simp only [List.flatMap_cons, List.length_append, cborFrameWords_length, ih,
        List.length_cons]
      omega

@[expose] def CborStackMem (maxDepth srcLen : Nat) (stk : List CborFrame)
    (ws : List (BitVec 64)) : Prop :=
  stk.length ≤ maxDepth ∧
  ws.length = 5 * maxDepth ∧
  (∀ fr ∈ stk, fr.kind ≤ 3 ∧ fr.rem < 2 ^ 64 ∧
    fr.prevStart ≤ fr.prevEnd ∧ fr.prevEnd ≤ srcLen ∧ fr.prevEnd < 2 ^ 64 ∧
    fr.curStart ≤ srcLen ∧ fr.curStart < 2 ^ 64) ∧
  ws.take (5 * stk.length) = stk.reverse.flatMap cborFrameWords

theorem CborStackMem_nil {maxDepth srcLen : Nat} {ws : List (BitVec 64)}
    (hlen : ws.length = 5 * maxDepth) : CborStackMem maxDepth srcLen [] ws :=
  ⟨Nat.zero_le _, hlen, fun _ h => by simp at h, by simp⟩

theorem CborStackMem_pop_drop {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws) :
    CborStackMem maxDepth srcLen rest ws := by
  rcases hm with ⟨hlen, hws, hb, htake⟩
  refine ⟨by simp at hlen; omega, hws, fun f hf => hb f (by simp [hf]), ?_⟩
  have h5 : 5 * rest.length ≤ 5 * (fr :: rest).length := by simp [List.length_cons]; omega
  have h1 := congrArg (List.take (5 * rest.length)) htake
  rw [List.take_take, Nat.min_eq_left h5] at h1
  have hl : (rest.reverse.flatMap cborFrameWords).length = 5 * rest.length := by
    rw [flatMap_cborFrameWords_length, List.length_reverse]
  rw [h1, List.reverse_cons, List.flatMap_append, ← hl, List.take_left]

private theorem flatMap_cborFrameWords_get {fr : CborFrame} {rest : List CborFrame}
    (j : Nat) (hj : j < 5) :
    (rest.reverse.flatMap cborFrameWords ++ cborFrameWords fr)[5 * rest.length + j]'(by
      rw [List.length_append, flatMap_cborFrameWords_length, List.length_reverse,
        cborFrameWords_length]; omega) =
      (cborFrameWords fr)[j]'(by simp [cborFrameWords_length, hj]) := by
  have hl : (rest.reverse.flatMap cborFrameWords).length = 5 * rest.length := by
    rw [flatMap_cborFrameWords_length, List.length_reverse]
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

theorem CborStackMem_head_word {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (j : Nat) (hj : j < 5) :
    ws[5 * rest.length + j]'(by rcases hm with ⟨hl, hws, _⟩; simp at hl; omega) =
      (cborFrameWords fr)[j]'(by simp [cborFrameWords_length, hj]) := by
  rcases hm with ⟨hl, hws, _, htake⟩
  have hlt : 5 * rest.length + j < 5 * (fr :: rest).length := by simp; omega
  have hg := congrArg (·[5 * rest.length + j]?) htake
  have hget1 : (ws.take (5 * (fr :: rest).length))[5 * rest.length + j]? =
      some (ws[5 * rest.length + j]'(by simp at hl; omega)) := by
    rw [List.getElem?_take, ite_eq_left hlt, List.getElem?_eq_getElem (by simp at hl; omega)]
  have hget2 : ((fr :: rest).reverse.flatMap cborFrameWords)[5 * rest.length + j]? =
      some ((cborFrameWords fr)[j]'(by simp [cborFrameWords_length, hj])) := by
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.getElem?_eq_getElem (by
        rw [List.length_append, flatMap_cborFrameWords_length, List.length_reverse,
          cborFrameWords_length]; omega),
      flatMap_cborFrameWords_get j hj]
  rw [hget1, hget2] at hg
  exact Option.some.inj hg

private theorem list_set_take_prefix {α : Type _} :
    ∀ (xs : List α) (i : Nat) (v : α) (k : Nat),
      k ≤ i → (xs.set i v).take k = xs.take k
  | [], _, _, _, _ => by simp
  | x :: xs, 0, v, 0, _ => by simp
  | x :: xs, 0, v, k + 1, hk => by omega
  | x :: xs, i + 1, v, 0, _ => by simp
  | x :: xs, i + 1, v, k + 1, hk => by
      simp only [List.set_cons_succ, List.take_succ_cons, list_set_take_prefix xs i v k (by omega)]

private theorem ws_take5_of_slots {maxDepth n : Nat} {fr : CborFrame} {stk : List CborFrame}
    {ws ws' : List (BitVec 64)}
    (hn : n = stk.length)
    (hlt : n < maxDepth)
    (hws' : ws'.length = 5 * maxDepth)
    (hrake : ws.take (5 * n) = stk.reverse.flatMap cborFrameWords)
    (hpre : ws'.take (5 * n) = ws.take (5 * n))
    (hw0 : ws'[5 * n + 0]'(by omega) = BitVec.ofNat 64 fr.kind)
    (hw1 : ws'[5 * n + 1]'(by omega) = BitVec.ofNat 64 fr.rem)
    (hw2 : ws'[5 * n + 2]'(by omega) = BitVec.ofNat 64 fr.prevStart)
    (hw3 : ws'[5 * n + 3]'(by omega) = BitVec.ofNat 64 fr.prevEnd)
    (hw4 : ws'[5 * n + 4]'(by omega) = BitVec.ofNat 64 fr.curStart) :
    ws'.take (5 * (fr :: stk).length) = (fr :: stk).reverse.flatMap cborFrameWords := by
  have h5r : 5 * (fr :: stk).length = 5 * n + 5 := by simp [hn]; omega
  have hle5 : 5 * n + 5 ≤ ws'.length := by omega
  rw [h5r, show 5 * n + 5 = (5 * n + 4) + 1 from rfl]
  rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hw4]
  have h4 : ws'.take (5 * n + 4) = ws'.take (5 * n + 3) ++ [BitVec.ofNat 64 fr.prevEnd] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hw3]
  have h3 : ws'.take (5 * n + 3) = ws'.take (5 * n + 2) ++ [BitVec.ofNat 64 fr.prevStart] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hw2]
  have h2 : ws'.take (5 * n + 2) = ws'.take (5 * n + 1) ++ [BitVec.ofNat 64 fr.rem] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hw1]
  have hw0' : ws'[5 * n]'(by omega) = BitVec.ofNat 64 fr.kind := hw0
  have h1 : ws'.take (5 * n + 1) = ws'.take (5 * n) ++ [BitVec.ofNat 64 fr.kind] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hw0']
  rw [h4, h3, h2, h1, hpre, hrake]
  simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, cborFrameWords, List.append_assoc, List.cons_append, List.nil_append]

theorem CborStackMem_set_frame {maxDepth srcLen : Nat} {fr fr' : CborFrame}
    {rest : List CborFrame} {ws ws' : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hws' : ws'.length = 5 * maxDepth)
    (hpre : ws'.take (5 * rest.length) = ws.take (5 * rest.length))
    (hw0 : ws'[5 * rest.length + 0]'(by rcases hm with ⟨hl, _⟩; simp at hl; omega) =
      BitVec.ofNat 64 fr'.kind)
    (hw1 : ws'[5 * rest.length + 1]'(by rcases hm with ⟨hl, _⟩; simp at hl; omega) =
      BitVec.ofNat 64 fr'.rem)
    (hw2 : ws'[5 * rest.length + 2]'(by rcases hm with ⟨hl, _⟩; simp at hl; omega) =
      BitVec.ofNat 64 fr'.prevStart)
    (hw3 : ws'[5 * rest.length + 3]'(by rcases hm with ⟨hl, _⟩; simp at hl; omega) =
      BitVec.ofNat 64 fr'.prevEnd)
    (hw4 : ws'[5 * rest.length + 4]'(by rcases hm with ⟨hl, _⟩; simp at hl; omega) =
      BitVec.ofNat 64 fr'.curStart)
    (hb' : fr'.kind ≤ 3 ∧ fr'.rem < 2 ^ 64 ∧ fr'.prevStart ≤ fr'.prevEnd ∧
      fr'.prevEnd ≤ srcLen ∧ fr'.prevEnd < 2 ^ 64 ∧ fr'.curStart ≤ srcLen ∧ fr'.curStart < 2 ^ 64) :
    CborStackMem maxDepth srcLen (fr' :: rest) ws' := by
  have hmrest : CborStackMem maxDepth srcLen rest ws := CborStackMem_pop_drop hm
  refine ⟨hm.1, hws', fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hmem
    · exact hb'
    · exact hm.2.2.1 f (by simp [hmem]),
   ws_take5_of_slots rfl (by have := hm.1; simp at this; omega) hws' hmrest.2.2.2 hpre
     hw0 hw1 hw2 hw3 hw4⟩

theorem CborStackMem_push {maxDepth srcLen : Nat} {fr : CborFrame} {stk : List CborFrame}
    {ws ws' : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen stk ws)
    (hlt : stk.length < maxDepth)
    (hws' : ws'.length = 5 * maxDepth)
    (hpre : ws'.take (5 * stk.length) = ws.take (5 * stk.length))
    (hw0 : ws'[5 * stk.length + 0]'(by omega) = BitVec.ofNat 64 fr.kind)
    (hw1 : ws'[5 * stk.length + 1]'(by omega) = BitVec.ofNat 64 fr.rem)
    (hw2 : ws'[5 * stk.length + 2]'(by omega) = BitVec.ofNat 64 fr.prevStart)
    (hw3 : ws'[5 * stk.length + 3]'(by omega) = BitVec.ofNat 64 fr.prevEnd)
    (hw4 : ws'[5 * stk.length + 4]'(by omega) = BitVec.ofNat 64 fr.curStart)
    (hb : fr.kind ≤ 3 ∧ fr.rem < 2 ^ 64 ∧ fr.prevStart ≤ fr.prevEnd ∧
      fr.prevEnd ≤ srcLen ∧ fr.prevEnd < 2 ^ 64 ∧ fr.curStart ≤ srcLen ∧ fr.curStart < 2 ^ 64) :
    CborStackMem maxDepth srcLen (fr :: stk) ws' :=
  ⟨by simp; omega, hws', fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hmem
    · exact hb
    · exact hm.2.2.1 f hmem,
   ws_take5_of_slots rfl hlt hws' hm.2.2.2 hpre hw0 hw1 hw2 hw3 hw4⟩

theorem list_set_take_lt {α : Type _} :
    ∀ (xs : List α) (i : Nat) (v : α) (k : Nat),
      k ≤ i → (xs.set i v).take k = xs.take k :=
  list_set_take_prefix

theorem cborPopFrames_take_prefix (src : List UInt8) (n pos : Nat) (stk : List CborFrame)
    (_hn : n ≤ src.length) (hpos : pos ≤ n)
    (hb : ∀ fr ∈ stk, fr.prevEnd ≤ n ∧ fr.curStart ≤ n) :
    cborPopFrames (src.take n) pos stk = cborPopFrames src pos stk := by
  induction stk with
  | nil => rfl
  | cons fr rest ih =>
      have hfb := hb fr (by simp)
      have hrb : ∀ f ∈ rest, f.prevEnd ≤ n ∧ f.curStart ≤ n := fun f hf => hb f (by simp [hf])
      unfold cborPopFrames
      by_cases hk0 : fr.kind = cborFrmArr
      · by_cases hrem : fr.rem ≤ 1
        · simp [hk0, cborFrmArr, hrem, ih hrb]
        · simp [hk0, cborFrmArr, hrem]
      · by_cases hk1 : fr.kind = cborFrmMapKeyFirst
        · simp [hk1, cborFrmArr, cborFrmMapKeyFirst]
        · by_cases hk2 : fr.kind = cborFrmMapKeyNext
          · have hp1 := sliceRange_take_prefix src n fr.prevStart fr.prevEnd hfb.1
            have hp2 := sliceRange_take_prefix src n fr.curStart pos hpos
            simp [hk2, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, hp1, hp2]
          · have h0f : (fr.kind == cborFrmArr) = false := beq_false_of_ne hk0
            have h1f : (fr.kind == cborFrmMapKeyFirst) = false := beq_false_of_ne hk1
            have h2f : (fr.kind == cborFrmMapKeyNext) = false := beq_false_of_ne hk2
            by_cases hrem : fr.rem ≤ 1
            · simp [h0f, h1f, h2f, hrem, ih hrb]
            · simp [h0f, h1f, h2f, hrem]

private theorem sliceRange_cons_of_lt (src : List UInt8) (a e : Nat)
    (ha : a < e) (he : e ≤ src.length) :
    sliceRange src a e = src[a]'(by omega) :: sliceRange src (a + 1) e := by
  unfold sliceRange
  rw [show e - a = (e - (a + 1)) + 1 by omega,
    List.drop_eq_getElem_cons (by omega : a < src.length), List.take_succ_cons]

private theorem cborLexLt_sliceRange_shift (src : List UInt8) (s1 e1 s2 e2 k : Nat)
    (hk1 : s1 + k ≤ e1) (hk2 : s2 + k ≤ e2) (he1 : e1 ≤ src.length) (he2 : e2 ≤ src.length)
    (hpre : ∀ (j : Nat) (_hj : j < k), src[s1 + j]'(by omega) = src[s2 + j]'(by omega)) :
    cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) =
      cborLexLt (sliceRange src (s1 + k) e1) (sliceRange src (s2 + k) e2) := by
  induction k generalizing s1 s2 with
  | zero => simp
  | succ k ih =>
      rw [ih s1 s2 (by omega) (by omega) (fun j hj => hpre j (by omega)),
        sliceRange_cons_of_lt src (s1 + k) e1 (by omega) he1,
        sliceRange_cons_of_lt src (s2 + k) e2 (by omega) he2,
        hpre k (by omega)]
      simp [cborLexLt, Nat.add_assoc]

theorem cborLexLt_sliceRange_step (src : List UInt8) (s1 e1 s2 e2 i n : Nat)
    (_h1 : s1 + i ≤ e1) (_h2 : s2 + i ≤ e2) (he1 : e1 ≤ src.length) (he2 : e2 ≤ src.length)
    (hn : n = min (e1 - s1) (e2 - s2)) (hi : i < n)
    (hpre : ∀ (j : Nat) (_hj : j < i), src[s1 + j]'(by omega) = src[s2 + j]'(by omega)) :
    (src[s1 + i]'(by omega) < src[s2 + i]'(by omega) →
      cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) = true) ∧
    (src[s1 + i]'(by omega) > src[s2 + i]'(by omega) →
      cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) = false) := by
  rw [hn] at hi
  have hi1 : i < e1 - s1 := Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hi2 : i < e2 - s2 := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
  rw [cborLexLt_sliceRange_shift src s1 e1 s2 e2 i (by omega) (by omega) he1 he2 hpre,
    sliceRange_cons_of_lt src (s1 + i) e1 (by omega) he1,
    sliceRange_cons_of_lt src (s2 + i) e2 (by omega) he2]
  refine ⟨fun hlt => by simp [cborLexLt, hlt], fun hgt => by
    have hnl : ¬ src[s1 + i] < src[s2 + i] := Nat.not_lt_of_gt hgt
    simp [cborLexLt, hnl, hgt]⟩

theorem cborLexLt_sliceRange_end (src : List UInt8) (s1 e1 s2 e2 n : Nat)
    (_h1 : s1 ≤ e1) (_h2 : s2 ≤ e2) (he1 : e1 ≤ src.length) (he2 : e2 ≤ src.length)
    (hn : n = min (e1 - s1) (e2 - s2))
    (hpre : ∀ (j : Nat) (_hj : j < n), src[s1 + j]'(by omega) = src[s2 + j]'(by omega)) :
    cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) = decide (e1 - s1 < e2 - s2) := by
  have hn1 : n ≤ e1 - s1 := by rw [hn]; exact Nat.min_le_left _ _
  have hn2 : n ≤ e2 - s2 := by rw [hn]; exact Nat.min_le_right _ _
  rw [cborLexLt_sliceRange_shift src s1 e1 s2 e2 n (by omega) (by omega) he1 he2 hpre]
  by_cases hl : e1 - s1 < e2 - s2
  · have hneq : n = e1 - s1 := by rw [hn]; omega
    rw [show sliceRange src (s1 + n) e1 = [] by
        unfold sliceRange; rw [show e1 - (s1 + n) = 0 by omega]; simp,
      sliceRange_cons_of_lt src (s2 + n) e2 (by omega) he2]
    simp [cborLexLt, hl]
  · have hneq : n = e2 - s2 := by rw [hn]; omega
    rw [show sliceRange src (s2 + n) e2 = [] by
        unfold sliceRange; rw [show e2 - (s2 + n) = 0 by omega]; simp]
    by_cases heq : e1 - s1 = e2 - s2
    · have hzero : e1 - (s1 + n) = 0 := by omega
      rw [show sliceRange src (s1 + n) e1 = [] by
        unfold sliceRange; rw [hzero]; simp]
      simp [cborLexLt, hl]
    · rw [sliceRange_cons_of_lt src (s1 + n) e1 (by omega) he1]
      simp [cborLexLt, hl]

theorem cborDecodeDetHeadAt_of_take {src : List UInt8} {n pos mt val nextPos : Nat}
    (hle : n ≤ src.length)
    (h : cborDecodeDetHeadAt (src.take n) pos = some (mt, val, nextPos)) :
    cborDecodeDetHeadAt src pos = some (mt, val, nextPos) := by
  unfold cborDecodeDetHeadAt at h ⊢
  by_cases hlt : pos < (src.take n).length
  · rw [dite_eq_left hlt] at h
    have hlt_n : pos < n := by rw [List.length_take_of_le hle] at hlt; exact hlt
    have hlt_src : pos < src.length := by omega
    rw [dite_eq_left hlt_src]
    dsimp only at h ⊢
    rw [List.getElem_take] at h
    by_cases hai : src[pos].toNat % 32 < 24
    · simp only [hai, ↓reduceIte] at h ⊢; exact h
    · simp only [hai, ↓reduceIte] at h ⊢
      by_cases hai27 : src[pos].toNat % 32 ≤ 27
      · simp only [hai27, ↓reduceIte] at h ⊢
        by_cases hbound : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ (src.take n).length
        · have hbn : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ n := by
            rw [List.length_take_of_le hle] at hbound; exact hbound
          have hb_src : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ src.length := by omega
          rw [ite_eq_left hbound] at h
          rw [sliceRange_take_prefix src n _ _ hbn] at h
          rw [ite_eq_left hb_src]
          exact h
        · rw [ite_eq_right hbound] at h; cases h
      · simp [hai27] at h
  · rw [dite_eq_right hlt] at h; cases h

theorem cborDecodeDetHeadAt_pos_lt {src : List UInt8} {pos mt val nextPos : Nat}
    (h : cborDecodeDetHeadAt src pos = some (mt, val, nextPos)) : pos < src.length := by
  unfold cborDecodeDetHeadAt at h
  by_cases hlt : pos < src.length
  · exact hlt
  · rw [dite_eq_right hlt] at h; cases h

theorem cborDecodeDetHeadAt_spec {src : List UInt8} {pos mt val nextPos : Nat}
    (hlt : pos < src.length)
    (h : cborDecodeDetHeadAt src pos = some (mt, val, nextPos)) :
    src[pos].toNat / 32 = mt ∧
    nextPos = pos + 1 + cborArgBytes (src[pos].toNat % 32) ∧
    (src[pos].toNat % 32 < 24 →
      cborArgBytes (src[pos].toNat % 32) = 0 ∧ val = src[pos].toNat % 32) ∧
    (¬ src[pos].toNat % 32 < 24 →
      24 ≤ src[pos].toNat % 32 ∧ src[pos].toNat % 32 ≤ 27 ∧
      pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ src.length ∧
      cborArgBytes (src[pos].toNat % 32) ≤ 8 ∧
      val = decodeBeNat (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32)))) ∧
    val < 2 ^ 64 ∧ pos < nextPos ∧ nextPos ≤ src.length := by
  unfold cborDecodeDetHeadAt at h
  rw [dite_eq_left hlt] at h
  dsimp only at h
  by_cases hai : src[pos].toNat % 32 < 24
  · simp only [hai, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hmt, hval, hnp⟩
    have h0 : cborArgBytes (src[pos].toNat % 32) = 0 := by
      unfold cborArgBytes; simp [show ¬ src[pos].toNat % 32 = 24 by omega,
        show ¬ src[pos].toNat % 32 = 25 by omega,
        show ¬ src[pos].toNat % 32 = 26 by omega,
        show ¬ src[pos].toNat % 32 = 27 by omega]
    refine ⟨hmt, by omega, fun _ => ⟨h0, hval.symm⟩, fun hno => False.elim (hno hai),
      by omega, by omega, by omega⟩
  · simp only [hai, ↓reduceIte] at h
    by_cases hai27 : src[pos].toNat % 32 ≤ 27
    · simp only [hai27, ↓reduceIte] at h
      by_cases hbound : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ src.length
      · simp only [hbound, ↓reduceIte] at h
        have hk8 : cborArgBytes (src[pos].toNat % 32) ≤ 8 := by
          rcases (by omega : src[pos].toNat % 32 = 24 ∨ src[pos].toNat % 32 = 25 ∨
            src[pos].toNat % 32 = 26 ∨ src[pos].toNat % 32 = 27) with h' | h' | h' | h' <;>
            simp [h', cborArgBytes]
        have hslen :
            (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))).length =
              cborArgBytes (src[pos].toNat % 32) := by
          rw [sliceRange_len src (pos + 1) _ (by omega) hbound]
          omega
        have hvlt :
            decodeBeNat
              (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))) <
              2 ^ 64 := by
          have := decodeBeNat_lt_pow
            (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32)))
          have hp :
              256 ^ (sliceRange src (pos + 1)
                (pos + 1 + cborArgBytes (src[pos].toNat % 32))).length ≤ 256 ^ 8 :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have e256 : 256 ^ 8 = 2 ^ 64 := by decide
          omega
        by_cases hm7 : src[pos].toNat / 32 = 7
        · simp only [hm7, ↓reduceIte, beq_self_eq_true] at h
          rcases (by omega : src[pos].toNat % 32 = 24 ∨ src[pos].toNat % 32 = 25 ∨
            src[pos].toNat % 32 = 26 ∨ src[pos].toNat % 32 = 27) with ha | ha | ha | ha <;>
            (simp only [ha, cborArgBytes] at h
             simp at h
             rcases h with ⟨_, hmt, hval, hnp⟩
             have hbn : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ src.length := hbound
             simp [ha, cborArgBytes] at hbn
             refine ⟨by omega, by simp [ha, cborArgBytes]; omega,
               fun hno => False.elim (hai hno),
               fun _ => ⟨by omega, by omega, hbound, hk8,
                 by simpa [ha, cborArgBytes] using hval.symm⟩,
               by simpa [← hval, ha, cborArgBytes] using hvlt, by omega, by omega⟩)
        · have hm7f : (src[pos].toNat / 32 == 7) = false := beq_false_of_ne hm7
          simp only [hm7f, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlow : decodeBeNat (sliceRange src (pos + 1)
              (pos + 1 + cborArgBytes (src[pos].toNat % 32))) < cborArgMin (src[pos].toNat % 32)
          · simp [hlow] at h
          · simp only [hlow, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hmt, hval, hnp⟩
            refine ⟨hmt, by omega, fun hno => False.elim (hai hno),
              fun _ => ⟨by omega, hai27, hbound, hk8, hval.symm⟩, by omega, by omega, by omega⟩
      · simp [hbound] at h
    · simp [hai27] at h

theorem cborDecodeDetHeadAt_isSome_ge {src : List UInt8} {n pos : Nat} (hle : n ≤ src.length)
    (hge : n ≤ pos) : (cborDecodeDetHeadAt (src.take n) pos).isSome = false := by
  unfold cborDecodeDetHeadAt
  simp [List.length_take_of_le hle, show ¬ pos < n by omega]

theorem cborStepDet_pos_gt {maxDepth : Nat} {bs : List UInt8} {pos : Nat}
    {stk : List CborFrame} {pos' : Nat} {stk' : List CborFrame} {fin : Bool}
    (h : cborStepDet maxDepth bs pos stk = some (pos', stk', fin)) :
    pos < pos' ∧ pos' ≤ bs.length := by
  unfold cborStepDet at h
  cases hd : cborDecodeDetHeadAt bs pos with
  | none => simp [hd] at h
  | some triple =>
      rcases triple with ⟨mt, val, p1⟩
      have hpos : pos < bs.length := cborDecodeDetHeadAt_pos_lt hd
      obtain ⟨_, _, _, _, _, hp1, hp1le⟩ := cborDecodeDetHeadAt_spec hpos hd
      simp only [hd] at h
      by_cases hsc : mt = 0 ∨ mt = 1 ∨ mt = 7
      · have hb : (mt == 0 || mt == 1 || mt == 7) = true := by
          rcases hsc with rfl | rfl | rfl <;> rfl
        rw [ite_eq_left hb] at h
        cases hp : cborPopFrames bs p1 stk with
        | none => simp [hp] at h
        | some s' => simp [hp] at h; omega
      · have hbf : (mt == 0 || mt == 1 || mt == 7) = false := by
          rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff]
          exact ⟨⟨beq_false_of_ne (fun e => hsc (Or.inl e)),
            beq_false_of_ne (fun e => hsc (Or.inr (Or.inl e)))⟩,
            beq_false_of_ne (fun e => hsc (Or.inr (Or.inr e)))⟩
        rw [ite_eq_right (by simp [hbf])] at h
        by_cases h2 : mt = 2
        · simp only [h2, ↓reduceIte, beq_self_eq_true] at h
          by_cases hle : val ≤ bs.length - p1
          · simp only [hle, ↓reduceIte] at h
            cases hp : cborPopFrames bs (p1 + val) stk <;> simp [hp] at h; omega
          · simp [hle] at h
        · simp only [h2, ↓reduceIte, beq_iff_eq] at h
          by_cases h3 : mt = 3
          · simp only [h3, ↓reduceIte] at h
            by_cases hle : val ≤ bs.length - p1
            · simp only [hle, ↓reduceIte] at h
              by_cases hu : validUtf8 (sliceRange bs p1 (p1 + val)) = true
              · simp only [hu, ↓reduceIte] at h
                cases hp : cborPopFrames bs (p1 + val) stk <;> simp [hp] at h; omega
              · simp [hu] at h
            · simp [hle] at h
          · simp only [h3, ↓reduceIte] at h
            by_cases h4 : mt = 4
            · simp only [h4, ↓reduceIte] at h
              by_cases hv0 : val = 0
              · simp only [hv0, ↓reduceIte] at h
                cases hp : cborPopFrames bs p1 stk <;> simp [hp] at h; omega
              · simp only [hv0, ↓reduceIte] at h
                by_cases hfit : val ≤ bs.length - p1 ∧ stk.length < maxDepth
                · simp [hfit] at h; omega
                · simp [hfit] at h
            · simp only [h4, ↓reduceIte] at h
              by_cases h5 : mt = 5
              · simp only [h5, ↓reduceIte] at h
                by_cases hv0 : val = 0
                · simp only [hv0, ↓reduceIte] at h
                  cases hp : cborPopFrames bs p1 stk <;> simp [hp] at h; omega
                · simp only [hv0, ↓reduceIte] at h
                  by_cases hfit : val ≤ (bs.length - p1) / 2 ∧ stk.length < maxDepth
                  · simp [hfit] at h; omega
                  · simp [hfit] at h
              · simp only [h5, ↓reduceIte] at h
                by_cases h6 : mt = 6
                · simp only [h6, ↓reduceIte] at h
                  by_cases hfit : p1 < bs.length ∧ stk.length < maxDepth
                  · simp [hfit] at h; omega
                  · simp [hfit] at h
                · simp [h6] at h

theorem cborRunDet_fuel_irrel (maxDepth : Nat) (bs : List UInt8)
    (pos : Nat) (stk : List CborFrame) (f1 f2 : Nat)
    (hle : pos ≤ bs.length) (hf1 : bs.length - pos + 1 ≤ f1) (hf2 : bs.length - pos + 1 ≤ f2) :
    cborRunDet maxDepth bs f1 pos stk = cborRunDet maxDepth bs f2 pos stk := by
  match f1, f2 with
  | 0, _ => omega
  | _, 0 => omega
  | f1 + 1, f2 + 1 =>
      unfold cborRunDet
      cases hs : cborStepDet maxDepth bs pos stk with
      | none => rfl
      | some res =>
          rcases res with ⟨pos', stk', fin⟩
          obtain ⟨hgt, hle'⟩ := cborStepDet_pos_gt hs
          cases fin with
          | true => rfl
          | false =>
              exact cborRunDet_fuel_irrel maxDepth bs pos' stk' f1 f2 hle'
                (by omega) (by omega)
termination_by f1

end
