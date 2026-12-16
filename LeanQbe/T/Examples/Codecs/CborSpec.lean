/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Codecs.Spec
import LeanQbe.T.Native.Std3Guard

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

private theorem d_true {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem n_mt32_lt {mt a : Nat} (hm : mt < 8) (ha : a < 32) : mt * 32 + a < 256 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 32 hm)
private theorem n_mt32_div {mt a : Nat} (ha : a < 32) : (mt * 32 + a) / 32 = mt := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (d_true rfl), Nat.div_eq_of_lt ha, Nat.zero_add]
private theorem n_mt32_mod {mt a : Nat} (ha : a < 32) : (mt * 32 + a) % 32 = a := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
private theorem n_ai24_27_cases {a : Nat} (h1 : 24 ≤ a) (h2 : a ≤ 27) :
    a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 := by
  by_cases h24 : a = 24
  · exact Or.inl h24
  · have h25' := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h1 (Ne.symm h24))
    by_cases h25 : a = 25
    · exact Or.inr (Or.inl h25)
    · have h26' := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h25' (Ne.symm h25))
      by_cases h26 : a = 26
      · exact Or.inr (Or.inr (Or.inl h26))
      · exact Or.inr (Or.inr (Or.inr
          (Nat.le_antisymm h2 (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h26' (Ne.symm h26))))))
private theorem n_ai28_31_cases {a : Nat} (h1 : 28 ≤ a) (h2 : a < 32) :
    a = 28 ∨ a = 29 ∨ a = 30 ∨ a = 31 := by
  have h : 24 ≤ a - 4 ∧ a - 4 ≤ 27 :=
    ⟨Nat.le_sub_of_add_le h1, Nat.sub_le_of_le_add (Nat.le_of_lt_succ h2)⟩
  rcases n_ai24_27_cases h.1 h.2 with e | e | e | e <;>
    have h4 : a = (a - 4) + 4 := (Nat.sub_add_cancel (Nat.le_trans (d_true rfl) h1)).symm <;>
    rw [e] at h4
  · exact Or.inl h4
  · exact Or.inr (Or.inl h4)
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact Or.inr (Or.inr (Or.inr h4))
private theorem n_not_lt_of_ge (c : Nat) {a b : Nat} (h : a ≤ b) (hc : decide (c ≤ a) = true) :
    ¬(b < c) := Nat.not_lt.mpr (Nat.le_trans (d_true hc) h)
private theorem n_ne_of_lt_c (c : Nat) {a b : Nat} (h : b < a) (hc : decide (a ≤ c) = true) :
    b ≠ c := Nat.ne_of_lt (Nat.lt_of_lt_of_le h (d_true hc))
private theorem n_mod_pow_div_mod (v k j : Nat) (hjk : j < k) :
    ((v % 256 ^ k) / 256 ^ j) % 256 = (v / 256 ^ j) % 256 := by
  have hpow : 256 ^ k = 256 ^ j * (256 * 256 ^ (k - j - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add, Nat.add_comm j, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.sub_pos_of_lt hjk), Nat.sub_add_cancel (Nat.le_of_lt hjk)]
  rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 256 _)]

theorem beBytesNat_length (k v : Nat) : (beBytesNat k v).length = k := by
  induction k generalizing v with | zero => rfl | succ k ih => simp [beBytesNat, ih]
theorem cborHeadBytes_length (mt val : Nat) :
    (cborHeadBytes mt val).length = cborHeadLen val := by
  unfold cborHeadBytes cborHeadLen; dsimp only
  by_cases h1 : val < 24
  · simp [h1]
  · simp only [h1, ↓reduceIte]; by_cases h2 : val < 0x100
    · simp [h2, beBytesNat_length]
    · simp only [h2, ↓reduceIte]; by_cases h3 : val < 0x10000
      · simp [h3, beBytesNat_length]
      · simp only [h3, ↓reduceIte]; by_cases h4 : val < 0x100000000 <;> simp [h4, beBytesNat_length]
private theorem decodeBeNatGo_shift (acc : Nat) (bs : List UInt8) :
    decodeBeNatGo acc bs = acc * 256 ^ bs.length + decodeBeNatGo 0 bs := by
  induction bs generalizing acc with
  | nil => simp [decodeBeNatGo]
  | cons b bs ih =>
      simp only [decodeBeNatGo, List.length_cons, Nat.zero_mul, Nat.zero_add]
      rw [ih (acc * 256 + b.toNat), ih b.toNat, Nat.pow_succ', Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm 256 (256 ^ bs.length), Nat.add_assoc]
private theorem decodeBeNat_cons (b : UInt8) (bs : List UInt8) :
    decodeBeNat (b :: bs) = b.toNat * 256 ^ bs.length + decodeBeNat bs := by
  unfold decodeBeNat; simp only [decodeBeNatGo, Nat.zero_mul, Nat.zero_add]
  exact decodeBeNatGo_shift b.toNat bs
theorem decodeBeNat_lt (xs : List UInt8) : decodeBeNat xs < 256 ^ xs.length := by
  induction xs with
  | nil => simp [decodeBeNat, decodeBeNatGo]
  | cons x xs ih =>
      rw [decodeBeNat_cons, List.length_cons, Nat.pow_succ']
      have hmul : x.toNat * 256 ^ xs.length + 256 ^ xs.length ≤ 256 * 256 ^ xs.length := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right (256 ^ xs.length) x.toFin.isLt
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left ih _) hmul

theorem decodeBeNat_beBytesNat (k v : Nat) :
    decodeBeNat (beBytesNat k v) = v % 256 ^ k := by
  induction k generalizing v with
  | zero => simp [beBytesNat, decodeBeNat, decodeBeNatGo, Nat.mod_one]
  | succ k ih =>
      simp only [beBytesNat, decodeBeNat_cons, beBytesNat_length, ih]
      have hpos : 0 < 256 ^ k := Nat.pow_pos (d_true rfl)
      rw [Nat.mod_mod _ _]
      have hlt : (v / 256 ^ k) % 256 < 256 := Nat.mod_lt _ (d_true rfl)
      have hof : (UInt8.ofNat ((v / 256 ^ k) % 256)).toNat = (v / 256 ^ k) % 256 := by
        simp [Nat.mod_eq_of_lt hlt]
      rw [hof, Nat.pow_succ']
      let B := 256 ^ k
      have hB : 0 < B := hpos
      have hq : v / B = 256 * (v / B / 256) + (v / B % 256) := (Nat.div_add_mod (v / B) 256).symm
      have h1 : v = B * (v / B) + v % B := (Nat.div_add_mod v B).symm
      have hqlt : (v / B % 256) + 1 ≤ 256 := Nat.mod_lt _ (d_true rfl)
      have hmul : (v / B % 256) * B + B ≤ 256 * B := by
        calc (v / B % 256) * B + B
            = (v / B % 256 + 1) * B := (Nat.succ_mul _ _).symm
          _ ≤ 256 * B := Nat.mul_le_mul_right B hqlt
      have hsmall : (v / B % 256) * B + v % B < 256 * B :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mod_lt v hB) _) hmul
      calc (v / B % 256) * B + v % B
          = ((v / B % 256) * B + v % B) % (256 * B) := (Nat.mod_eq_of_lt hsmall).symm
        _ = ((256 * B) * (v / B / 256) + ((v / B % 256) * B + v % B)) % (256 * B) := by
            rw [Nat.mul_add_mod_self_left]
        _ = (B * (256 * (v / B / 256) + v / B % 256) + v % B) % (256 * B) := by
            have hre : (256 * B) * (v / B / 256) + ((v / B % 256) * B + v % B) =
                B * (256 * (v / B / 256) + v / B % 256) + v % B := by
              rw [Nat.mul_comm 256 B, Nat.mul_assoc, Nat.mul_comm (v / B % 256) B,
                ← Nat.add_assoc, ← Nat.mul_add]
            rw [hre]
        _ = v % (256 * B) := by rw [← hq, ← h1]

theorem beBytesNat_decodeBeNat (xs : List UInt8) :
    beBytesNat xs.length (decodeBeNat xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, decodeBeNat_cons, beBytesNat]
      have hx : x.toNat < 256 := x.toFin.isLt
      have hpos : 0 < 256 ^ xs.length := Nat.pow_pos (d_true rfl)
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
  subst hk; exact ⟨List.take_left, List.drop_left⟩

theorem cborDecodeHead_cborEncodeHead {mt val : Nat} {rest : List UInt8}
    {hdr : List UInt8} (henc : cborEncodeHead mt val = some hdr) :
    cborDecodeHead (hdr ++ rest) = some (mt, val, rest) := by
  unfold cborEncodeHead at henc
  by_cases hvalid : (cborHeadArgValid mt val && decide (val < 0x10000000000000000)) = true
  · simp only [hvalid, ↓reduceIte, Option.some.injEq] at henc; subst henc
    have harg := (Bool.and_eq_true_iff.mp hvalid).1
    have hval : val < 0x10000000000000000 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hvalid).2
    have hmt : mt < 8 := by
      unfold cborHeadArgValid at harg
      rcases Bool.or_eq_true_iff.mp harg with h7 | h7
      · exact Nat.lt_trans (of_decide_eq_true h7) (d_true rfl)
      · have hm : mt = 7 := (Nat.beq_eq_true_eq mt 7).mp (Bool.and_eq_true_iff.mp h7).1
        rw [hm]; exact d_true rfl
    have hmt_mod : mt % 8 = mt := Nat.mod_eq_of_lt hmt
    have h7range : mt = 7 → val < 24 ∨ (32 ≤ val ∧ val < 256) := by
      intro hm7; subst hm7; unfold cborHeadArgValid at harg; simp at harg; exact harg
    unfold cborHeadBytes; dsimp only
    by_cases h24 : val < 24
    · have ha32 : val < 32 := Nat.lt_trans h24 (d_true rfl)
      simp [h24, hmt_mod, cborDecodeHead, Nat.mod_eq_of_lt (n_mt32_lt hmt ha32),
        n_mt32_div ha32, n_mt32_mod ha32]
    · by_cases h256 : val < 0x100
      · have hlen1 := beBytesNat_length 1 val
        obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 1 val) rest 1 hlen1
        have hdec : decodeBeNat (beBytesNat 1 val) = val := by
          rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt h256
        have hmin_ok : ¬ (val < if (mt == 7) = true then 32 else 24) := by
          by_cases hm : mt = 7
          · simp only [hm, beq_self_eq_true, ↓reduceIte]
            exact (h7range hm).elim (fun h => absurd h h24) (fun ⟨hlo, _⟩ => Nat.not_lt.mpr hlo)
          · simp [beq_false_of_ne hm, h24]
        simp [h24, h256, hmt_mod, cborDecodeHead,
          Nat.mod_eq_of_lt (n_mt32_lt hmt (d_true rfl : 24 < 32)),
          n_mt32_div (d_true rfl : 24 < 32), n_mt32_mod (d_true rfl : 24 < 32),
          cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen1]
        simpa using Nat.not_lt.mp hmin_ok
      · have h7n : (mt == 7) = false := beq_false_of_ne fun hm7 =>
          (h7range hm7).elim h24 (fun ⟨_, hhi⟩ => h256 hhi)
        by_cases h64k : val < 0x10000
        · have hlen2 := beBytesNat_length 2 val
          obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 2 val) rest 2 hlen2
          have hdec : decodeBeNat (beBytesNat 2 val) = val := by
            rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt h64k
          simp [h24, h256, h64k, hmt_mod, cborDecodeHead, h7n,
            Nat.mod_eq_of_lt (n_mt32_lt hmt (d_true rfl : 25 < 32)),
            n_mt32_div (d_true rfl : 25 < 32), n_mt32_mod (d_true rfl : 25 < 32),
            cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen2]
        · by_cases h4g : val < 0x100000000
          · have hlen4 := beBytesNat_length 4 val
            obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 4 val) rest 4 hlen4
            have hdec : decodeBeNat (beBytesNat 4 val) = val := by
              rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt h4g
            simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeHead, h7n,
              Nat.mod_eq_of_lt (n_mt32_lt hmt (d_true rfl : 26 < 32)),
              n_mt32_div (d_true rfl : 26 < 32), n_mt32_mod (d_true rfl : 26 < 32),
              cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen4]
          · have hlen8 := beBytesNat_length 8 val
            obtain ⟨htake, hdrop⟩ := list_take_drop_append (beBytesNat 8 val) rest 8 hlen8
            have hdec : decodeBeNat (beBytesNat 8 val) = val := by
              rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt hval
            simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeHead, h7n,
              Nat.mod_eq_of_lt (n_mt32_lt hmt (d_true rfl : 27 < 32)),
              n_mt32_div (d_true rfl : 27 < 32), n_mt32_mod (d_true rfl : 27 < 32),
              cborArgBytes, cborArgMin, htake, hdrop, hdec, hlen8]
  · simp [hvalid] at henc

theorem cborDecodeBytes_cborEncodeBytes {isText : Bool} {bs enc : List UInt8}
    (henc : cborEncodeBytes isText bs = some enc) :
    cborDecodeBytes (if isText then 3 else 2) enc = some bs := by
  unfold cborEncodeBytes at henc
  by_cases htxt : (isText && !validUtf8 bs) = true
  · simp [htxt] at henc
  · simp only [Bool.eq_false_iff.mpr htxt, Bool.false_eq_true, ↓reduceIte] at henc
    by_cases hlen : bs.length < 0x10000000000000000
    · simp only [hlen, ↓reduceIte, Option.some.injEq] at henc; subst henc
      have hv : cborHeadArgValid (if isText then 3 else 2) bs.length = true := by
        cases isText <;> simp [cborHeadArgValid]
      have hh : cborEncodeHead (if isText then 3 else 2) bs.length =
          some (cborHeadBytes (if isText then 3 else 2) bs.length) := by
        simp [cborEncodeHead, hv, hlen]
      have hdec := cborDecodeHead_cborEncodeHead (rest := bs) hh
      unfold cborDecodeBytes
      cases isText
      · simp only [Bool.false_eq_true, ↓reduceIte] at hdec; simp [hdec]
      · simp only [↓reduceIte] at hdec
        have hutf : validUtf8 bs = true := by
          cases hv : validUtf8 bs
          · simp [hv] at htxt
          · rfl
        simp [hdec, hutf]
    · simp [hlen] at henc

private theorem cborHead_of_bounds (m a v : Nat) (ib : UInt8)
    (hm : m < 8) (ha_lo : 24 ≤ a) (ha_hi : a ≤ 27)
    (hib : UInt8.ofNat (m * 32 + a) = ib)
    (hmin : cborArgMin a ≤ v) (hmax : v < 256 ^ cborArgBytes a) :
    cborHeadLen v = cborArgBytes a + 1 ∧
      cborHeadBytes m v = ib :: beBytesNat (cborArgBytes a) v := by
  have hm_mod : m % 8 = m := Nat.mod_eq_of_lt hm
  rcases n_ai24_27_cases ha_lo ha_hi with rfl | rfl | rfl | rfl
  · simp [cborArgMin, cborArgBytes] at hmin hmax ⊢
    simp [cborHeadLen, cborHeadBytes, hm_mod, Nat.not_lt.mpr hmin, hmax, hib]
  · simp [cborArgMin, cborArgBytes] at hmin hmax ⊢
    simp [cborHeadLen, cborHeadBytes, hm_mod, n_not_lt_of_ge 24 hmin rfl,
      Nat.not_lt.mpr hmin, hmax, hib]
  · simp [cborArgMin, cborArgBytes] at hmin hmax ⊢
    simp [cborHeadLen, cborHeadBytes, hm_mod, n_not_lt_of_ge 24 hmin rfl,
      n_not_lt_of_ge 0x100 hmin rfl, Nat.not_lt.mpr hmin, hmax, hib]
  · simp [cborArgMin, cborArgBytes] at hmin hmax ⊢
    simp [cborHeadLen, cborHeadBytes, hm_mod, n_not_lt_of_ge 24 hmin rfl,
      n_not_lt_of_ge 0x100 hmin rfl, n_not_lt_of_ge 0x10000 hmin rfl, Nat.not_lt.mpr hmin, hib]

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
      have hm : m < 8 := (Nat.div_lt_iff_lt_mul (d_true rfl)).mpr hib
      have hmod_m : m % 8 = m := Nat.mod_eq_of_lt hm
      have hdecomp : m * 32 + a = ib.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod ib.toNat 32
      have hof : UInt8.ofNat (m * 32 + a) = ib := by rw [hdecomp]; exact UInt8.ofNat_toNat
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
        rcases h with ⟨hmt, hval, hrest⟩; subst mt val rest
        have hvalid : cborHeadArgValid m a = true := by
          unfold cborHeadArgValid
          by_cases hm7 : m < 7
          · simp [hm7]
          · have hm_eq : m = 7 := Nat.le_antisymm (Nat.le_of_lt_succ hm) (Nat.not_lt.mp hm7)
            simp [hm_eq, ha24]
        have hval_lt : a < 0x10000000000000000 := Nat.lt_trans ha24 (d_true rfl)
        have hlen : cborHeadLen a = 1 := by simp [cborHeadLen, ha24]
        refine ⟨?_, by simp [hlen]⟩
        simp [cborEncodeHead, hvalid, hval_lt, cborHeadBytes, ha24, hmod_m, hlen, hof]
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
                rcases h with ⟨hmt, hval, hrest⟩; subst mt val rest
                let k := cborArgBytes a; let v := decodeBeNat (tl.take k)
                have htl_ge : k ≤ tl.length := Nat.not_lt.mp hshort
                have htake_len : (tl.take k).length = k := List.length_take_of_le htl_ge
                have hv_lt : v < 256 ^ k := by simpa [v, htake_len] using decodeBeNat_lt (tl.take k)
                have hbe : beBytesNat k v = tl.take k := by
                  simpa [v, htake_len] using beBytesNat_decodeBeNat (tl.take k)
                have hmt_arg : cborHeadArgValid m v = true := by
                  unfold cborHeadArgValid
                  by_cases hm_lt7 : m < 7
                  · simp [hm_lt7]
                  · have hm_eq7 : m = 7 :=
                      Nat.le_antisymm (Nat.le_of_lt_succ hm) (Nat.not_lt.mp hm_lt7)
                    have ha_eq24 : a = 24 := by have hsub := hm7; simp [hm_eq7] at hsub; exact hsub
                    have hk1 : k = 1 := by simp [k, cborArgBytes, ha_eq24]
                    have hb_lt : v < 256 := by simpa [hk1] using hv_lt
                    simp [hm_eq7]; right
                    exact ⟨by simpa [hm_eq7] using Nat.not_lt.mp hlow, hb_lt⟩
                have hmin_ge : cborArgMin a ≤ v := by
                  by_cases hm_eq7 : (m == 7) = true
                  · have hm7n : m = 7 := (Nat.beq_eq_true_eq m 7).mp hm_eq7
                    have ha_eq24 : a = 24 := by have hsub := hm7; simp [hm7n] at hsub; exact hsub
                    have hv32 : 32 ≤ v := by simpa [hm_eq7] using Nat.not_lt.mp hlow
                    simp [cborArgMin, ha_eq24]; exact Nat.le_trans (d_true rfl) hv32
                  · simp only [hm_eq7, Bool.false_eq_true, ↓reduceIte] at hlow
                    exact Nat.not_lt.mp hlow
                obtain ⟨hlen, hbytes⟩ :=
                  cborHead_of_bounds m a v ib hm (Nat.not_lt.mp ha24) ha27 hof hmin_ge hv_lt
                have hlt64 : v < 0x10000000000000000 := by
                  dsimp only [k] at hv_lt
                  rcases n_ai24_27_cases (Nat.not_lt.mp ha24) ha27 with h24 | h25 | h26 | h27
                  · rw [h24] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (d_true rfl)
                  · rw [h25] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (d_true rfl)
                  · rw [h26] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (d_true rfl)
                  · rw [h27] at hv_lt; exact Nat.lt_of_lt_of_le hv_lt (d_true rfl)
                have hcond : (cborHeadArgValid m v && decide (v < 0x10000000000000000)) = true := by
                  simp [hmt_arg, hlt64]
                refine ⟨?_, ?_⟩
                · unfold cborEncodeHead; rw [ite_eq_left hcond, hbytes, hbe, hlen]; rfl
                · rw [hlen]; simp only [List.take_succ_cons, List.cons_append]
                  congr 1; exact (List.take_append_drop k tl).symm
          · rw [ite_eq_right ha27] at h; cases h

theorem cborEncodeHead_inj {mt1 v1 mt2 v2 : Nat} {hdr : List UInt8}
    (h1 : cborEncodeHead mt1 v1 = some hdr)
    (h2 : cborEncodeHead mt2 v2 = some hdr) :
    mt1 = mt2 ∧ v1 = v2 := by
  have d1 := cborDecodeHead_cborEncodeHead (rest := []) h1
  have d2 := cborDecodeHead_cborEncodeHead (rest := []) h2
  rw [d1] at d2; cases d2; exact ⟨rfl, rfl⟩

theorem cborDecodeHead_rejects_indef {ib : UInt8} {rest : List UInt8}
    (hai : 28 ≤ ib.toNat % 32) :
    cborDecodeHead (ib :: rest) = none := by
  unfold cborDecodeHead; dsimp only
  simp [n_not_lt_of_ge 24 hai rfl, Nat.not_le.mpr (Nat.lt_of_lt_of_le (d_true rfl : 27 < 28) hai)]

theorem cborDecodeHead_rejects_overlong {mt ai : Nat} {arg rest : List UInt8}
    (hmt : mt < 7) (hai_lo : 24 ≤ ai) (hai_hi : ai ≤ 27)
    (hlen : arg.length = cborArgBytes ai)
    (hover : decodeBeNat arg < cborArgMin ai) :
    cborDecodeHead (UInt8.ofNat (mt * 32 + ai) :: (arg ++ rest)) = none := by
  have hmt8 : mt < 8 := Nat.lt_trans hmt (d_true rfl)
  have hai32 : ai < 32 := Nat.lt_of_le_of_lt hai_hi (d_true rfl)
  have hm7 : (mt == 7) = false := beq_false_of_ne (Nat.ne_of_lt hmt)
  have htake : (arg ++ rest).take (cborArgBytes ai) = arg := by rw [← hlen]; exact List.take_left
  unfold cborDecodeHead; dsimp only
  simp [Nat.mod_eq_of_lt (n_mt32_lt hmt8 hai32), n_mt32_div hai32, n_mt32_mod hai32,
    hm7, htake, Nat.not_lt.mpr hai_lo, hai_hi, hover]

private theorem sliceRange_drop1 (a : UInt8) (xs : List UInt8) (hi : Nat) :
    sliceRange (a :: xs) 1 hi = xs.take (hi - 1) := rfl

theorem cborDecodeDetHeadAt_cborHeadBytes {mt val : Nat} {rest : List UInt8}
    (hmt : mt < 7) (hval : val < 0x10000000000000000) :
    cborDecodeDetHeadAt (cborHeadBytes mt val ++ rest) 0 =
      some (mt, val, cborHeadLen val) := by
  have hmt8 : mt < 8 := Nat.lt_trans hmt (d_true rfl)
  have hmt_mod : mt % 8 = mt := Nat.mod_eq_of_lt hmt8
  have h7n : (mt == 7) = false := beq_false_of_ne (Nat.ne_of_lt hmt)
  unfold cborHeadBytes cborHeadLen; dsimp only
  by_cases h24 : val < 24
  · have ha32 : val < 32 := Nat.lt_trans h24 (d_true rfl)
    simp [h24, hmt_mod, cborDecodeDetHeadAt, Nat.mod_eq_of_lt (n_mt32_lt hmt8 ha32),
      n_mt32_div ha32, n_mt32_mod ha32]
  · by_cases h256 : val < 0x100
    · have hlen1 := beBytesNat_length 1 val
      have hdec : decodeBeNat (beBytesNat 1 val) = val := by
        rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt h256
      simp [h24, h256, hmt_mod, cborDecodeDetHeadAt,
        Nat.mod_eq_of_lt (n_mt32_lt hmt8 (d_true rfl : 24 < 32)),
        n_mt32_div (d_true rfl : 24 < 32), n_mt32_mod (d_true rfl : 24 < 32),
        sliceRange_drop1, cborArgBytes, cborArgMin, hlen1, List.take_left', hdec, h7n]
    · by_cases h64k : val < 0x10000
      · have hlen2 := beBytesNat_length 2 val
        have hdec : decodeBeNat (beBytesNat 2 val) = val := by
          rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt h64k
        simp [h24, h256, h64k, hmt_mod, cborDecodeDetHeadAt,
          Nat.mod_eq_of_lt (n_mt32_lt hmt8 (d_true rfl : 25 < 32)),
          n_mt32_div (d_true rfl : 25 < 32), n_mt32_mod (d_true rfl : 25 < 32),
          sliceRange_drop1, cborArgBytes, cborArgMin, hlen2, List.take_left', hdec, h7n]
      · by_cases h4g : val < 0x100000000
        · have hlen4 := beBytesNat_length 4 val
          have hdec : decodeBeNat (beBytesNat 4 val) = val := by
            rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt h4g
          simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeDetHeadAt,
            Nat.mod_eq_of_lt (n_mt32_lt hmt8 (d_true rfl : 26 < 32)),
            n_mt32_div (d_true rfl : 26 < 32), n_mt32_mod (d_true rfl : 26 < 32),
            sliceRange_drop1, cborArgBytes, cborArgMin, hlen4, List.take_left', hdec, h7n]
        · have hlen8 := beBytesNat_length 8 val
          have hdec : decodeBeNat (beBytesNat 8 val) = val := by
            rw [decodeBeNat_beBytesNat]; exact Nat.mod_eq_of_lt hval
          simp [h24, h256, h64k, h4g, hmt_mod, cborDecodeDetHeadAt,
            Nat.mod_eq_of_lt (n_mt32_lt hmt8 (d_true rfl : 27 < 32)),
            n_mt32_div (d_true rfl : 27 < 32), n_mt32_mod (d_true rfl : 27 < 32),
            sliceRange_drop1, cborArgBytes, cborArgMin, hlen8, List.take_left', hdec, h7n]

theorem cborValidDet_cborEncodeBytes {isText : Bool} {bs enc : List UInt8}
    (henc : cborEncodeBytes isText bs = some enc) :
    cborValidDet enc = true := by
  unfold cborEncodeBytes at henc
  by_cases htxt : (isText && !validUtf8 bs) = true
  · rw [ite_eq_left htxt] at henc; cases henc
  · rw [ite_eq_right htxt] at henc
    by_cases hlen : bs.length < 0x10000000000000000
    · rw [ite_eq_left hlen] at henc; cases henc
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
      have hlen_pos : 0 < (hdr ++ bs).length := by
        rw [List.length_append, hhdr_len]; exact Nat.lt_of_lt_of_le hhead_pos (Nat.le_add_right _ _)
      have hne : (hdr ++ bs).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (by intro h0; rw [h0] at hlen_pos; simp at hlen_pos)
      have hsl : sliceRange (hdr ++ bs) hdr.length (hdr.length + bs.length) = bs := by
        simp [sliceRange]
      unfold cborValidDet cborValidDetDepth
      rw [show cborHeadBytes (if isText = true then 3 else 2) bs.length = hdr from rfl, hne,
        Bool.not_false, Bool.true_and]
      cases hN : (hdr ++ bs).length with
      | zero => simp [hN] at hlen_pos
      | succ m =>
          simp only [cborRunDet, cborStepDet, hh]
          cases isText
          · simp [mt, cborPopFrames, List.length_append]
          · simp only [mt]
            have hutf : validUtf8 bs = true := by
              cases hv : validUtf8 bs
              · simp [hv] at htxt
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
      | cons _ _ => simp [cborLexLt]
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
              have heq : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
                (Nat.le_antisymm (Nat.le_of_not_lt hgt') (Nat.le_of_not_lt hxy')))
              subst heq; simp [hxy] at h ⊢; exact ih h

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
                · have hxz : x < z :=
                    UInt8.lt_iff_toNat_lt.mpr (Nat.lt_trans hxyn (UInt8.lt_iff_toNat_lt.mp hyz))
                  simp [hxz]
                · by_cases hyzg : y > z
                  · simp [hyz, hyzg] at h2
                  · have hyzgn : ¬ z.toNat < y.toNat := fun h => hyzg (UInt8.lt_iff_toNat_lt.mpr h)
                    have hxz : x < z :=
                      UInt8.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hxyn (Nat.le_of_not_lt hyzgn))
                    simp [hxz]
              · by_cases hxyg : x > y
                · simp [hxy, hxyg] at h1
                · have h1n : ¬ x.toNat < y.toNat := fun h => hxy (UInt8.lt_iff_toNat_lt.mpr h)
                  have h2n : ¬ y.toNat < x.toNat := fun h => hxyg (UInt8.lt_iff_toNat_lt.mpr h)
                  have hxy_eq : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
                    (Nat.le_antisymm (Nat.le_of_not_lt h2n) (Nat.le_of_not_lt h1n)))
                  subst hxy_eq
                  by_cases hxz : x < z
                  · simp [hxz]
                  · by_cases hxzg : x > z
                    · simp [hxz, hxzg] at h2
                    · simp [hxy] at h1; simp [hxz, hxzg] at h2 ⊢; exact ih h1 h2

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
  rw [h1, BitVec.toNat_umod, BitVec.toNat_sub]; simp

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
  unfold cborF64Canonical; dsimp only
  have hu_le : ¬ (UInt64.ofBitVec (fbits &&& 9223372036854775807#64) >
      (9218868437227405312 : UInt64)) := fun hlt => h1 hlt
  have hu_ne0 : ((UInt64.ofBitVec (fbits &&& 9223372036854775807#64) == 0) ||
      (UInt64.ofBitVec (fbits &&& 9223372036854775807#64) == 9218868437227405312)) = false := by
    rw [Bool.or_eq_false_iff]
    exact ⟨beq_false_of_ne (fun h => h2 (congrArg UInt64.toBitVec h)),
      beq_false_of_ne (fun h => h3 (congrArg UInt64.toBitVec h))⟩
  have hexp_ge : (874 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) := by
    simpa [UInt64.le_iff_toBitVec_le, BitVec.le_def] using h4
  have hexp_lt :
      ¬ (897 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) := by
    simpa [UInt64.le_iff_toBitVec_le, BitVec.le_def] using h6
  have hexp_le : UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) ≤ (896 : UInt64) := by
    rw [UInt64.le_iff_toBitVec_le, BitVec.le_def]
    exact Nat.le_of_lt_succ (Nat.lt_of_not_ge h6)
  have hexp_sh :
      UInt64.ofBitVec (fbits &&& 9223372036854775807#64) >>> 52 =
        UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) := by
    apply UInt64.toBitVec_inj.mp; simp
  have hf :
      (decide ((897 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52)) &&
        decide (UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) ≤ (1150 : UInt64))) =
        false := by rw [decide_eq_false hexp_lt, Bool.false_and]
  have ht :
      (decide ((874 : UInt64) ≤ UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52)) &&
        decide (UInt64.ofBitVec ((fbits &&& 9223372036854775807#64) >>> 52) ≤ (896 : UInt64))) =
        true := by rw [decide_eq_true hexp_ge, decide_eq_true hexp_le, Bool.true_and]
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
  refine h2b _ _ ?_; simp only [bne_iff_ne]; rw [heq]

theorem decodeBeNatGo_lt_pow (acc : Nat) (xs : List UInt8) :
    decodeBeNatGo acc xs < (acc + 1) * 256 ^ xs.length := by
  induction xs generalizing acc with
  | nil => simp [decodeBeNatGo]
  | cons x xs ih =>
      simp only [decodeBeNatGo, List.length_cons, Nat.pow_succ]
      have hx : x.toNat < 256 := x.toNat_lt
      have h1 := ih (acc * 256 + x.toNat)
      have h2 : acc * 256 + x.toNat + 1 ≤ (acc + 1) * 256 := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]; exact Nat.add_le_add_left hx _
      have h3 :
          (acc * 256 + x.toNat + 1) * 256 ^ xs.length ≤
            (acc + 1) * (256 ^ xs.length * 256) := by
        rw [Nat.mul_comm (256 ^ xs.length) 256, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ h2
      exact Nat.lt_of_lt_of_le h1 h3

theorem decodeBeNat_lt_pow (xs : List UInt8) :
    decodeBeNat xs < 256 ^ xs.length := by
  unfold decodeBeNat; simpa using decodeBeNatGo_lt_pow 0 xs

theorem bv64_getLsbD_of_lt_pow (b : BitVec 64) (i : Nat) (h : b.toNat < 2 ^ i) :
    b.getLsbD i = false :=
  Nat.testBit_lt_two_pow h

theorem bv64_shl8_or {v b : BitVec 64} (hv : v.toNat < 2 ^ 56) (hb : b.toNat < 256) :
    ((v <<< 8) ||| b).toNat = v.toNat * 256 + b.toNat := by
  have h1 : (v <<< 8) &&& b = 0#64 := BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · rw [BitVec.getLsbD_shiftLeft]; simp [Nat.not_le.mpr h8]
    · have hbi : b.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (d_true rfl : 0 < 2) (Nat.le_of_not_lt h8))
      rw [bv64_getLsbD_of_lt_pow b i hbi, Bool.and_false]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ h1, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hlt : v.toNat * 256 + b.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right 256 hv)
  have hm : (v.toNat <<< 8) % 2 ^ 64 = v.toNat * 256 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ b.toNat) hlt)]
  rw [hm, Nat.mod_eq_of_lt hlt]

theorem list_take_slice_append_step (dst src : List UInt8) (dstOff srcOff i : Nat)
    (hsrc : srcOff + i < src.length) (hdst : dstOff + i < dst.length) :
    ((dst.take dstOff ++ sliceRange src srcOff (srcOff + i) ++
        dst.drop (dstOff + i)).set (dstOff + i) src[srcOff + i]) =
      dst.take dstOff ++ sliceRange src srcOff (srcOff + (i + 1)) ++
        dst.drop (dstOff + (i + 1)) := by
  have hslen : (sliceRange src srcOff (srcOff + i)).length = i :=
    sliceRange_len_add src srcOff i (Nat.le_of_lt hsrc)
  have h1len : (dst.take dstOff ++ sliceRange src srcOff (srcOff + i)).length = dstOff + i := by
    rw [List.length_append, List.length_take, hslen,
      Nat.min_eq_left (Nat.le_trans (Nat.le_add_right dstOff i) (Nat.le_of_lt hdst))]
  rw [List.set_append_right _ _ (Nat.le_of_eq h1len), h1len, Nat.sub_self]
  have hd : dst.drop (dstOff + i) = dst[dstOff + i] :: dst.drop (dstOff + i + 1) :=
    List.drop_eq_getElem_cons hdst
  rw [hd, List.set_cons_zero, sliceRange_succ src srcOff i hsrc]
  simp only [List.append_assoc, List.cons_append]; rfl

theorem u8_bv64_eq_ofNat {mt val : BitVec 64}
    (hmt : mt.toNat < 8) (hval : val.toNat < 32) :
    UInt8.ofBitVec (BitVec.setWidth 8 (mt <<< 5 ||| val)) =
      UInt8.ofNat (mt.toNat * 32 + val.toNat) := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  have h1 : (mt <<< 5) &&& val = 0#64 := BitVec.eq_of_getLsbD_eq fun i _ => by
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h5 : i < 5
    · rw [BitVec.getLsbD_shiftLeft]; simp [Nat.not_le.mpr h5]
    · have hv : val.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le hval (Nat.pow_le_pow_right (d_true rfl : 0 < 2) (Nat.le_of_not_lt h5))
      rw [bv64_getLsbD_of_lt_pow val i hv, Bool.and_false]
  have hadd : mt <<< 5 ||| val = mt <<< 5 + val := (BitVec.add_eq_or_of_and_eq_zero _ _ h1).symm
  have h2 := congrArg BitVec.toNat hadd
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at h2
  have hlt : mt.toNat * 32 + val.toNat < 256 := n_mt32_lt hmt hval
  have hsum : mt.toNat * 32 + val.toNat < 2 ^ 64 := Nat.lt_trans hlt (d_true rfl)
  have hsh : mt.toNat * 32 % 2 ^ 64 = mt.toNat * 32 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ val.toNat) hsum)
  rw [hsh, Nat.mod_eq_of_lt hsum] at h2
  simp only [BitVec.toNat_setWidth]; rw [h2]; simp

theorem u8_ofNat_mod256 (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp

private theorem u8_be_byte (v k j : Nat) (hjk : j < k) :
    UInt8.ofNat (((v % 256 ^ k) / 256 ^ j) % 256) = UInt8.ofNat (v / 256 ^ j) := by
  rw [n_mod_pow_div_mod v k j hjk, u8_ofNat_mod256]

theorem beBytesNat_len1 (v : Nat) : beBytesNat 1 v = [UInt8.ofNat v] := by
  simp [beBytesNat, u8_ofNat_mod256]

theorem beBytesNat_len2 {v : Nat} (_hv : v < 65536) :
    beBytesNat 2 v = [UInt8.ofNat (v / 256), UInt8.ofNat v] := by
  simp only [beBytesNat, Nat.pow_one, Nat.pow_zero, Nat.div_one, List.cons.injEq, and_true]
  exact ⟨u8_ofNat_mod256 _, by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl 256), u8_ofNat_mod256]⟩

theorem beBytesNat_len4 {v : Nat} (_hv : v < 4294967296) :
    beBytesNat 4 v =
      [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536),
       UInt8.ofNat (v / 256), UInt8.ofNat v] := by
  simp only [beBytesNat, List.cons.injEq, and_true, Nat.pow_zero, Nat.div_one]
  refine ⟨u8_ofNat_mod256 _, u8_be_byte v 3 2 (d_true rfl), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (d_true rfl : 2 ≤ 3))]
    exact u8_be_byte v 2 1 (d_true rfl)
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (d_true rfl : 2 ≤ 3)),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 256 (d_true rfl : 1 ≤ 2)),
      Nat.mod_mod_of_dvd _ (Nat.dvd_refl 256), u8_ofNat_mod256]

theorem beBytesNat_len8 (v : Nat) :
    beBytesNat 8 v =
      [UInt8.ofNat (v / 2 ^ 56), UInt8.ofNat (v / 2 ^ 48),
       UInt8.ofNat (v / 2 ^ 40), UInt8.ofNat (v / 2 ^ 32),
       UInt8.ofNat (v / 2 ^ 24), UInt8.ofNat (v / 2 ^ 16),
       UInt8.ofNat (v / 2 ^ 8), UInt8.ofNat v] := by
  simp only [beBytesNat, List.cons.injEq, and_true, Nat.pow_zero, Nat.div_one]
  have hm : ∀ (a b : Nat), b ≤ a → v % 256 ^ a % 256 ^ b = v % 256 ^ b :=
    fun _ _ h => Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow 256 h)
  rw [hm 7 6 (d_true rfl), hm 6 5 (d_true rfl), hm 5 4 (d_true rfl), hm 4 3 (d_true rfl),
    hm 3 2 (d_true rfl), hm 2 1 (d_true rfl)]
  refine ⟨u8_ofNat_mod256 _, u8_be_byte v 7 6 (d_true rfl), u8_be_byte v 6 5 (d_true rfl),
    u8_be_byte v 5 4 (d_true rfl), u8_be_byte v 4 3 (d_true rfl), u8_be_byte v 3 2 (d_true rfl),
    u8_be_byte v 2 1 (d_true rfl), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_refl 256), u8_ofNat_mod256]

theorem decodeBeNat_snoc (xs : List UInt8) (b : UInt8) :
    decodeBeNat (xs ++ [b]) = decodeBeNat xs * 256 + b.toNat := by
  have hgo : ∀ acc xs, decodeBeNatGo acc (xs ++ [b]) = decodeBeNatGo acc xs * 256 + b.toNat := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => simp only [List.cons_append, decodeBeNatGo, ih]
  exact hgo 0 xs

theorem take_add1_splice_zero (xs : List UInt8) (b : UInt8) : ([b] ++ xs).take 1 = [b] := rfl

theorem take_add1_splice (xs : List UInt8) (k : Nat) (b : UInt8) (hk : k ≤ xs.length) :
    (xs.take k ++ [b] ++ xs.drop (k + 1)).take (k + 1) = xs.take k ++ [b] := by
  have h1 : (xs.take k ++ [b]).length = k + 1 := by simp [List.length_take_of_le hk]
  exact List.take_left' h1

theorem splice_eq_set :
    ∀ (xs : List UInt8) (k : Nat) (b : UInt8), k < xs.length →
      xs.take k ++ [b] ++ xs.drop (k + 1) = xs.set k b
  | [], _, _, hk => by simp at hk
  | x :: xs, 0, b, _ => by simp
  | x :: xs, k + 1, b, hk => by
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.set_cons_succ]
      congr 1; exact splice_eq_set xs k b (Nat.lt_of_succ_lt_succ hk)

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
    · exact Nat.lt_trans (of_decide_eq_true h7) (d_true rfl)
    · have hm : mt.toNat = 7 := (Nat.beq_eq_true_eq _ 7).mp (Bool.and_eq_true_iff.mp h7).1
      rw [hm]; exact d_true rfl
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
  rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt

theorem u8_bv64_div32 (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec >>> 5).toNat = b.toNat / 32 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (d_true rfl)), Nat.shiftRight_eq_div_pow]

theorem nat_land_31 (k : Nat) : k &&& 31 = k % 32 :=
  Nat.and_two_pow_sub_one_eq_mod k 5

theorem u8_bv64_mod32 (b : UInt8) :
    (BitVec.setWidth 64 b.toBitVec &&& 31#64).toNat = b.toNat % 32 := by
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (d_true rfl)),
    show (31#64 : BitVec 64).toNat = 31 from rfl]
  exact nat_land_31 b.toNat

theorem u8_ofNat_bv64_setWidth (x : UInt8) :
    UInt8.ofNat (BitVec.setWidth 64 x.toBitVec).toNat = x := by
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

theorem cborHeadLen_of_ext {ai val : Nat} (hlo : 24 ≤ ai) (hhi : ai ≤ 27)
    (hmin : cborArgMin ai ≤ val) (hlt : val < 256 ^ cborArgBytes ai) :
    cborHeadLen val = 1 + cborArgBytes ai := by
  rcases n_ai24_27_cases hlo hhi with rfl | rfl | rfl | rfl
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen; simp [Nat.not_lt.mpr hmin, hlt]
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen; simp [n_not_lt_of_ge 24 hmin rfl, Nat.not_lt.mpr hmin, hlt]
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen
    simp [n_not_lt_of_ge 24 hmin rfl, n_not_lt_of_ge 256 hmin rfl, Nat.not_lt.mpr hmin, hlt]
  · simp [cborArgMin, cborArgBytes] at hmin hlt ⊢
    unfold cborHeadLen
    simp [n_not_lt_of_ge 24 hmin rfl, n_not_lt_of_ge 256 hmin rfl,
      n_not_lt_of_ge 65536 hmin rfl, Nat.not_lt.mpr hmin]

theorem cborArgBytes_eq_zero_of_c0 {ai : Nat} (h32 : ai < 32) (h24 : ¬ ai < 24)
    (h0 : ¬ (24 ≤ ai ∧ ai ≤ 27)) : cborArgBytes ai = 0 := by
  have hge28 : 28 ≤ ai :=
    Nat.succ_le_of_lt (Nat.lt_of_not_ge fun h27 => h0 ⟨Nat.not_lt.mp h24, h27⟩)
  rcases n_ai28_31_cases hge28 h32 with rfl | rfl | rfl | rfl <;> rfl

theorem cborDecodeHead_extMin_none {mt ai : Nat} (hlo : 24 ≤ ai) (hhi : ai ≤ 27)
    (hmv : (if mt = 7 then if ai = 24 then 32#64 else 0xffffffffffffffff#64
            else BitVec.ofNat 64 (cborArgMin ai)) = 0xffffffffffffffff#64) :
    mt = 7 ∧ ai ≠ 24 := by
  by_cases h7 : mt = 7
  · exact ⟨h7, fun h24 => by simp [h7, h24] at hmv⟩
  · exfalso
    rcases n_ai24_27_cases hlo hhi with rfl | rfl | rfl | rfl <;> simp [h7, cborArgMin] at hmv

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
        List.length_cons, Nat.mul_succ, Nat.add_comm]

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
  refine ⟨Nat.le_of_succ_le hlen, hws, fun f hf => hb f (by simp [hf]), ?_⟩
  have h5 : 5 * rest.length ≤ 5 * (fr :: rest).length := Nat.mul_le_mul_left 5 (Nat.le_succ _)
  have h1 := congrArg (List.take (5 * rest.length)) htake
  rw [List.take_take, Nat.min_eq_left h5] at h1
  have hl : (rest.reverse.flatMap cborFrameWords).length = 5 * rest.length := by
    rw [flatMap_cborFrameWords_length, List.length_reverse]
  rw [h1, List.reverse_cons, List.flatMap_append, ← hl, List.take_left]

private theorem flatMap_cborFrameWords_get {fr : CborFrame} {rest : List CborFrame}
    (j : Nat) (hj : j < 5) :
    (rest.reverse.flatMap cborFrameWords ++ cborFrameWords fr)[5 * rest.length + j]'(by
      rw [List.length_append, flatMap_cborFrameWords_length, List.length_reverse,
        cborFrameWords_length]; exact Nat.add_lt_add_left hj _) =
      (cborFrameWords fr)[j]'(by simp [cborFrameWords_length, hj]) := by
  have hl : (rest.reverse.flatMap cborFrameWords).length = 5 * rest.length := by
    rw [flatMap_cborFrameWords_length, List.length_reverse]
  rw [List.getElem_append_right (hl ▸ Nat.le_add_right _ _)]
  congr 1; rw [hl, Nat.add_sub_cancel_left]

private theorem n_slot_lt {n maxDepth k : Nat} (hlt : n < maxDepth) (hk : k < 5) :
    5 * n + k < 5 * maxDepth :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (5 * n))
    (Nat.mul_succ 5 n ▸ Nat.mul_le_mul_left 5 hlt)

theorem CborStackMem_head_word {maxDepth srcLen : Nat} {fr : CborFrame} {rest : List CborFrame}
    {ws : List (BitVec 64)} (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (j : Nat) (hj : j < 5) :
    ws[5 * rest.length + j]'(by rw [hm.2.1]; exact n_slot_lt hm.1 hj) =
      (cborFrameWords fr)[j]'(by simp [cborFrameWords_length, hj]) := by
  rcases hm with ⟨hl, hws, _, htake⟩
  have hlt : 5 * rest.length + j < 5 * (fr :: rest).length := by
    rw [List.length_cons, Nat.mul_succ]; exact Nat.add_lt_add_left hj _
  have hltWs : 5 * rest.length + j < ws.length := by rw [hws]; exact n_slot_lt hl hj
  have hg := congrArg (·[5 * rest.length + j]?) htake
  have hget1 : (ws.take (5 * (fr :: rest).length))[5 * rest.length + j]? =
      some (ws[5 * rest.length + j]'hltWs) := by
    rw [List.getElem?_take, ite_eq_left hlt, List.getElem?_eq_getElem hltWs]
  have hget2 : ((fr :: rest).reverse.flatMap cborFrameWords)[5 * rest.length + j]? =
      some ((cborFrameWords fr)[j]'(by simp [cborFrameWords_length, hj])) := by
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    rw [List.getElem?_eq_getElem (by
        rw [List.length_append, flatMap_cborFrameWords_length, List.length_reverse,
          cborFrameWords_length]; exact Nat.add_lt_add_left hj _),
      flatMap_cborFrameWords_get j hj]
  rw [hget1, hget2] at hg
  exact Option.some.inj hg

private theorem list_set_take_prefix {α : Type _} :
    ∀ (xs : List α) (i : Nat) (v : α) (k : Nat),
      k ≤ i → (xs.set i v).take k = xs.take k
  | [], _, _, _, _ => by simp
  | x :: xs, 0, v, 0, _ => by simp
  | _ :: _, 0, _, k + 1, hk => absurd hk (Nat.not_le.mpr (Nat.succ_pos k))
  | x :: xs, i + 1, v, 0, _ => by simp
  | x :: xs, i + 1, v, k + 1, hk => by
      simp only [List.set_cons_succ, List.take_succ_cons,
        list_set_take_prefix xs i v k (Nat.le_of_succ_le_succ hk)]

private theorem ws_take5_of_slots {maxDepth n : Nat} {fr : CborFrame} {stk : List CborFrame}
    {ws ws' : List (BitVec 64)}
    (hn : n = stk.length)
    (hlt : n < maxDepth)
    (hws' : ws'.length = 5 * maxDepth)
    (hrake : ws.take (5 * n) = stk.reverse.flatMap cborFrameWords)
    (hpre : ws'.take (5 * n) = ws.take (5 * n))
    (hw0 : ws'[5 * n + 0]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.kind)
    (hw1 : ws'[5 * n + 1]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.rem)
    (hw2 : ws'[5 * n + 2]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.prevStart)
    (hw3 : ws'[5 * n + 3]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.prevEnd)
    (hw4 : ws'[5 * n + 4]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.curStart) :
    ws'.take (5 * (fr :: stk).length) = (fr :: stk).reverse.flatMap cborFrameWords := by
  have h5r : 5 * (fr :: stk).length = 5 * n + 5 := by rw [List.length_cons, ← hn, Nat.mul_succ]
  have hsl : ∀ k < 5, 5 * n + k < ws'.length := fun _ hk => hws'.symm ▸ n_slot_lt hlt hk
  rw [h5r, show 5 * n + 5 = (5 * n + 4) + 1 from rfl,
    List.take_add_one, List.getElem?_eq_getElem (hsl 4 (d_true rfl)), Option.toList_some, hw4]
  have h4 : ws'.take (5 * n + 4) = ws'.take (5 * n + 3) ++ [BitVec.ofNat 64 fr.prevEnd] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (hsl 3 (d_true rfl)), Option.toList_some, hw3]
  have h3 : ws'.take (5 * n + 3) = ws'.take (5 * n + 2) ++ [BitVec.ofNat 64 fr.prevStart] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (hsl 2 (d_true rfl)), Option.toList_some, hw2]
  have h2 : ws'.take (5 * n + 2) = ws'.take (5 * n + 1) ++ [BitVec.ofNat 64 fr.rem] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (hsl 1 (d_true rfl)), Option.toList_some, hw1]
  have h0lt : 5 * n < ws'.length := Nat.add_zero (5 * n) ▸ hsl 0 (d_true rfl)
  have hw0' : ws'[5 * n]'h0lt = BitVec.ofNat 64 fr.kind := hw0
  have h1 : ws'.take (5 * n + 1) = ws'.take (5 * n) ++ [BitVec.ofNat 64 fr.kind] := by
    rw [List.take_add_one, List.getElem?_eq_getElem h0lt, Option.toList_some, hw0']
  rw [h4, h3, h2, h1, hpre, hrake]
  simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, cborFrameWords, List.append_assoc, List.cons_append, List.nil_append]

theorem CborStackMem_set_frame {maxDepth srcLen : Nat} {fr fr' : CborFrame}
    {rest : List CborFrame} {ws ws' : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen (fr :: rest) ws)
    (hws' : ws'.length = 5 * maxDepth)
    (hpre : ws'.take (5 * rest.length) = ws.take (5 * rest.length))
    (hw0 : ws'[5 * rest.length + 0]'(by rw [hws']; exact n_slot_lt hm.1 (d_true rfl)) =
      BitVec.ofNat 64 fr'.kind)
    (hw1 : ws'[5 * rest.length + 1]'(by rw [hws']; exact n_slot_lt hm.1 (d_true rfl)) =
      BitVec.ofNat 64 fr'.rem)
    (hw2 : ws'[5 * rest.length + 2]'(by rw [hws']; exact n_slot_lt hm.1 (d_true rfl)) =
      BitVec.ofNat 64 fr'.prevStart)
    (hw3 : ws'[5 * rest.length + 3]'(by rw [hws']; exact n_slot_lt hm.1 (d_true rfl)) =
      BitVec.ofNat 64 fr'.prevEnd)
    (hw4 : ws'[5 * rest.length + 4]'(by rw [hws']; exact n_slot_lt hm.1 (d_true rfl)) =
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
   ws_take5_of_slots rfl hm.1 hws' hmrest.2.2.2 hpre hw0 hw1 hw2 hw3 hw4⟩

theorem CborStackMem_push {maxDepth srcLen : Nat} {fr : CborFrame} {stk : List CborFrame}
    {ws ws' : List (BitVec 64)}
    (hm : CborStackMem maxDepth srcLen stk ws)
    (hlt : stk.length < maxDepth)
    (hws' : ws'.length = 5 * maxDepth)
    (hpre : ws'.take (5 * stk.length) = ws.take (5 * stk.length))
    (hw0 : ws'[5 * stk.length + 0]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.kind)
    (hw1 : ws'[5 * stk.length + 1]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.rem)
    (hw2 : ws'[5 * stk.length + 2]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.prevStart)
    (hw3 : ws'[5 * stk.length + 3]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.prevEnd)
    (hw4 : ws'[5 * stk.length + 4]'(by rw [hws']; exact n_slot_lt hlt (d_true rfl)) =
      BitVec.ofNat 64 fr.curStart)
    (hb : fr.kind ≤ 3 ∧ fr.rem < 2 ^ 64 ∧ fr.prevStart ≤ fr.prevEnd ∧
      fr.prevEnd ≤ srcLen ∧ fr.prevEnd < 2 ^ 64 ∧ fr.curStart ≤ srcLen ∧ fr.curStart < 2 ^ 64) :
    CborStackMem maxDepth srcLen (fr :: stk) ws' :=
  ⟨hlt, hws', fun f hf => by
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
    sliceRange src a e = src[a]'(Nat.lt_of_lt_of_le ha he) :: sliceRange src (a + 1) e := by
  unfold sliceRange
  have hsub : e - a = (e - (a + 1)) + 1 := by
    rw [Nat.sub_add_eq]; exact (Nat.sub_add_cancel (Nat.sub_pos_of_lt ha)).symm
  rw [hsub, List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le ha he), List.take_succ_cons]

private theorem cborLexLt_sliceRange_shift (src : List UInt8) (s1 e1 s2 e2 k : Nat)
    (hk1 : s1 + k ≤ e1) (hk2 : s2 + k ≤ e2) (he1 : e1 ≤ src.length) (he2 : e2 ≤ src.length)
    (hpre : ∀ (j : Nat) (hj : j < k),
      src[s1 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj s1) (Nat.le_trans hk1 he1)) =
      src[s2 + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj s2) (Nat.le_trans hk2 he2))) :
    cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) =
      cborLexLt (sliceRange src (s1 + k) e1) (sliceRange src (s2 + k) e2) := by
  induction k generalizing s1 s2 with
  | zero => simp
  | succ k ih =>
      have hk1' : s1 + k ≤ e1 := Nat.le_of_succ_le hk1
      have hk2' : s2 + k ≤ e2 := Nat.le_of_succ_le hk2
      rw [ih s1 s2 hk1' hk2' (fun j hj => hpre j (Nat.lt_succ_of_lt hj)),
        sliceRange_cons_of_lt src (s1 + k) e1 hk1 he1,
        sliceRange_cons_of_lt src (s2 + k) e2 hk2 he2,
        hpre k (Nat.lt_succ_self k)]
      simp [cborLexLt, Nat.add_assoc]

theorem cborLexLt_sliceRange_step (src : List UInt8) (s1 e1 s2 e2 i n : Nat)
    (_h1 : s1 + i ≤ e1) (_h2 : s2 + i ≤ e2) (he1 : e1 ≤ src.length) (he2 : e2 ≤ src.length)
    (hn : n = min (e1 - s1) (e2 - s2)) (hi : i < n)
    (hpre : ∀ (j : Nat) (_hj : j < i),
      src[s1 + j]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left _hj s1) (Nat.le_trans _h1 he1)) =
      src[s2 + j]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left _hj s2) (Nat.le_trans _h2 he2))) :
    (src[s1 + i]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub'
          (Nat.lt_of_lt_of_le (hn ▸ hi) (Nat.min_le_left _ _))) he1) <
      src[s2 + i]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub'
          (Nat.lt_of_lt_of_le (hn ▸ hi) (Nat.min_le_right _ _))) he2) →
      cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) = true) ∧
    (src[s1 + i]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub'
          (Nat.lt_of_lt_of_le (hn ▸ hi) (Nat.min_le_left _ _))) he1) >
      src[s2 + i]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub'
          (Nat.lt_of_lt_of_le (hn ▸ hi) (Nat.min_le_right _ _))) he2) →
      cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) = false) := by
  rw [hn] at hi
  have hi1 : s1 + i < e1 := Nat.add_lt_of_lt_sub' (Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _))
  have hi2 : s2 + i < e2 := Nat.add_lt_of_lt_sub' (Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _))
  rw [cborLexLt_sliceRange_shift src s1 e1 s2 e2 i _h1 _h2 he1 he2 hpre,
    sliceRange_cons_of_lt src (s1 + i) e1 hi1 he1,
    sliceRange_cons_of_lt src (s2 + i) e2 hi2 he2]
  refine ⟨fun hlt => by simp [cborLexLt, hlt], fun hgt => by
    have hnl : ¬ src[s1 + i] < src[s2 + i] := Nat.not_lt_of_gt hgt
    simp [cborLexLt, hnl, hgt]⟩

theorem cborLexLt_sliceRange_end (src : List UInt8) (s1 e1 s2 e2 n : Nat)
    (_h1 : s1 ≤ e1) (_h2 : s2 ≤ e2) (he1 : e1 ≤ src.length) (he2 : e2 ≤ src.length)
    (hn : n = min (e1 - s1) (e2 - s2))
    (hpre : ∀ (j : Nat) (_hj : j < n),
      src[s1 + j]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub'
          (Nat.lt_of_lt_of_le (hn ▸ _hj) (Nat.min_le_left _ _))) he1) =
      src[s2 + j]'(by
        exact Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub'
          (Nat.lt_of_lt_of_le (hn ▸ _hj) (Nat.min_le_right _ _))) he2)) :
    cborLexLt (sliceRange src s1 e1) (sliceRange src s2 e2) = decide (e1 - s1 < e2 - s2) := by
  have hn1 : n ≤ e1 - s1 := by rw [hn]; exact Nat.min_le_left _ _
  have hn2 : n ≤ e2 - s2 := by rw [hn]; exact Nat.min_le_right _ _
  have hs1n : s1 + n ≤ e1 :=
    Nat.add_comm n s1 ▸ Nat.sub_add_cancel _h1 ▸ Nat.add_le_add_right hn1 s1
  have hs2n : s2 + n ≤ e2 :=
    Nat.add_comm n s2 ▸ Nat.sub_add_cancel _h2 ▸ Nat.add_le_add_right hn2 s2
  rw [cborLexLt_sliceRange_shift src s1 e1 s2 e2 n hs1n hs2n he1 he2 hpre]
  by_cases hl : e1 - s1 < e2 - s2
  · have hneq : n = e1 - s1 := by rw [hn]; exact Nat.min_eq_left (Nat.le_of_lt hl)
    have hzero : e1 - (s1 + n) = 0 := by
      rw [hneq, Nat.add_comm s1, Nat.sub_add_cancel _h1, Nat.sub_self]
    have hlt2 : s2 + n < e2 := Nat.add_lt_of_lt_sub' (hneq ▸ hl)
    rw [show sliceRange src (s1 + n) e1 = [] by unfold sliceRange; rw [hzero]; rfl,
      sliceRange_cons_of_lt src (s2 + n) e2 hlt2 he2]
    simp [cborLexLt, hl]
  · have hneq : n = e2 - s2 := by rw [hn]; exact Nat.min_eq_right (Nat.le_of_not_lt hl)
    have hzero2 : e2 - (s2 + n) = 0 := by
      rw [hneq, Nat.add_comm s2, Nat.sub_add_cancel _h2, Nat.sub_self]
    rw [show sliceRange src (s2 + n) e2 = [] by unfold sliceRange; rw [hzero2]; rfl]
    by_cases heq : e1 - s1 = e2 - s2
    · have hzero1 : e1 - (s1 + n) = 0 := by
        rw [hneq, ← heq, Nat.add_comm s1, Nat.sub_add_cancel _h1, Nat.sub_self]
      rw [show sliceRange src (s1 + n) e1 = [] by unfold sliceRange; rw [hzero1]; rfl]
      simp [cborLexLt, hl]
    · have hlt1 : s1 + n < e1 :=
        Nat.add_lt_of_lt_sub' (hneq ▸ Nat.lt_of_le_of_ne (Nat.le_of_not_lt hl) (Ne.symm heq))
      rw [sliceRange_cons_of_lt src (s1 + n) e1 hlt1 he1]
      simp [cborLexLt, hl]

theorem cborDecodeDetHeadAt_of_take {src : List UInt8} {n pos mt val nextPos : Nat}
    (hle : n ≤ src.length)
    (h : cborDecodeDetHeadAt (src.take n) pos = some (mt, val, nextPos)) :
    cborDecodeDetHeadAt src pos = some (mt, val, nextPos) := by
  unfold cborDecodeDetHeadAt at h ⊢
  by_cases hlt : pos < (src.take n).length
  · rw [dite_eq_left hlt] at h
    have hlt_n : pos < n := by rw [List.length_take_of_le hle] at hlt; exact hlt
    have hlt_src : pos < src.length := Nat.lt_of_lt_of_le hlt_n hle
    rw [dite_eq_left hlt_src]; dsimp only at h ⊢; rw [List.getElem_take] at h
    by_cases hai : src[pos].toNat % 32 < 24
    · simp only [hai, ↓reduceIte] at h ⊢; exact h
    · simp only [hai, ↓reduceIte] at h ⊢
      by_cases hai27 : src[pos].toNat % 32 ≤ 27
      · simp only [hai27, ↓reduceIte] at h ⊢
        by_cases hbound : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ (src.take n).length
        · have hbn : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ n := by
            rw [List.length_take_of_le hle] at hbound; exact hbound
          have hb_src : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ src.length :=
            Nat.le_trans hbn hle
          rw [ite_eq_left hbound] at h
          rw [sliceRange_take_prefix src n _ _ hbn] at h
          rw [ite_eq_left hb_src]; exact h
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
  rw [dite_eq_left hlt] at h; dsimp only at h
  by_cases hai : src[pos].toNat % 32 < 24
  · simp only [hai, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hmt, hval, hnp⟩
    have h0 : cborArgBytes (src[pos].toNat % 32) = 0 := by
      unfold cborArgBytes
      simp [n_ne_of_lt_c 24 hai rfl, n_ne_of_lt_c 25 hai rfl,
        n_ne_of_lt_c 26 hai rfl, n_ne_of_lt_c 27 hai rfl]
    refine ⟨hmt, by rw [← hnp, h0, Nat.add_zero], fun _ => ⟨h0, hval.symm⟩,
      fun hno => False.elim (hno hai), hval ▸ Nat.lt_trans hai (d_true rfl),
      hnp ▸ Nat.lt_succ_self pos, hnp ▸ Nat.succ_le_of_lt hlt⟩
  · simp only [hai, ↓reduceIte] at h
    have hai24 : 24 ≤ src[pos].toNat % 32 := Nat.not_lt.mp hai
    by_cases hai27 : src[pos].toNat % 32 ≤ 27
    · simp only [hai27, ↓reduceIte] at h
      by_cases hbound : pos + 1 + cborArgBytes (src[pos].toNat % 32) ≤ src.length
      · simp only [hbound, ↓reduceIte] at h
        have hk8 : cborArgBytes (src[pos].toNat % 32) ≤ 8 := by
          rcases n_ai24_27_cases hai24 hai27 with h' | h' | h' | h' <;> simp [h', cborArgBytes]
        have hslen :
            (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))).length =
              cborArgBytes (src[pos].toNat % 32) :=
          sliceRange_len_add src (pos + 1) _ hbound
        have hvlt :
            decodeBeNat
              (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32))) <
              2 ^ 64 := by
          have h1 := decodeBeNat_lt_pow
            (sliceRange src (pos + 1) (pos + 1 + cborArgBytes (src[pos].toNat % 32)))
          have hp : 256 ^ cborArgBytes (src[pos].toNat % 32) ≤ 256 ^ 8 :=
            Nat.pow_le_pow_right (d_true rfl) hk8
          rw [hslen] at h1
          exact Nat.lt_of_lt_of_le h1
            (Nat.le_trans hp (Nat.le_of_eq (show 256 ^ 8 = 2 ^ 64 from rfl)))
        by_cases hm7 : src[pos].toNat / 32 = 7
        · simp only [hm7, ↓reduceIte, beq_self_eq_true] at h
          rcases n_ai24_27_cases hai24 hai27 with ha | ha | ha | ha <;>
            (simp only [ha, cborArgBytes] at h
             simp at h
             rcases h with ⟨_, hmt, hval, hnp⟩
             refine ⟨hm7.trans hmt, by simp [← hnp, ha, cborArgBytes],
               fun hno => False.elim (hai hno),
               fun _ => ⟨hai24, hai27, hbound, hk8,
                 by simpa [ha, cborArgBytes] using hval.symm⟩,
               by simpa [← hval, ha, cborArgBytes] using hvlt,
               (by
                 rw [← hnp]
                 exact Nat.lt_of_lt_of_le (Nat.lt_succ_self pos) (Nat.le_add_right _ _)),
               by rw [← hnp]; simpa [ha, cborArgBytes] using hbound⟩)
        · have hm7f : (src[pos].toNat / 32 == 7) = false := beq_false_of_ne hm7
          simp only [hm7f, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hlow : decodeBeNat (sliceRange src (pos + 1)
              (pos + 1 + cborArgBytes (src[pos].toNat % 32))) < cborArgMin (src[pos].toNat % 32)
          · simp [hlow] at h
          · simp only [hlow, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨hmt, hval, hnp⟩
            refine ⟨hmt, hnp.symm, fun hno => False.elim (hai hno),
              fun _ => ⟨hai24, hai27, hbound, hk8, hval.symm⟩, hval ▸ hvlt,
              hnp ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self pos) (Nat.le_add_right _ _),
              hnp ▸ hbound⟩
      · simp [hbound] at h
    · simp [hai27] at h

theorem cborDecodeDetHeadAt_isSome_ge {src : List UInt8} {n pos : Nat} (hle : n ≤ src.length)
    (hge : n ≤ pos) : (cborDecodeDetHeadAt (src.take n) pos).isSome = false := by
  unfold cborDecodeDetHeadAt
  simp [List.length_take_of_le hle, Nat.not_lt.mpr hge]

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
        | some s' => simp [hp] at h; rcases h with ⟨rfl, _, _⟩; exact ⟨hp1, hp1le⟩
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
            cases hp : cborPopFrames bs (p1 + val) stk <;> simp [hp] at h
            rcases h with ⟨rfl, _, _⟩
            exact ⟨Nat.lt_of_lt_of_le hp1 (Nat.le_add_right p1 val),
              Nat.add_comm val p1 ▸ Nat.sub_add_cancel hp1le ▸ Nat.add_le_add_right hle p1⟩
          · simp [hle] at h
        · simp only [h2, ↓reduceIte, beq_iff_eq] at h
          by_cases h3 : mt = 3
          · simp only [h3, ↓reduceIte] at h
            by_cases hle : val ≤ bs.length - p1
            · simp only [hle, ↓reduceIte] at h
              by_cases hu : validUtf8 (sliceRange bs p1 (p1 + val)) = true
              · simp only [hu, ↓reduceIte] at h
                cases hp : cborPopFrames bs (p1 + val) stk <;> simp [hp] at h
                rcases h with ⟨rfl, _, _⟩
                exact ⟨Nat.lt_of_lt_of_le hp1 (Nat.le_add_right p1 val),
                  Nat.add_comm val p1 ▸ Nat.sub_add_cancel hp1le ▸ Nat.add_le_add_right hle p1⟩
              · simp [hu] at h
            · simp [hle] at h
          · simp only [h3, ↓reduceIte] at h
            by_cases h4 : mt = 4
            · simp only [h4, ↓reduceIte] at h
              by_cases hv0 : val = 0
              · simp only [hv0, ↓reduceIte] at h
                cases hp : cborPopFrames bs p1 stk <;> simp [hp] at h
                rcases h with ⟨rfl, _, _⟩; exact ⟨hp1, hp1le⟩
              · simp only [hv0, ↓reduceIte] at h
                by_cases hfit : val ≤ bs.length - p1 ∧ stk.length < maxDepth
                · simp [hfit] at h; rcases h with ⟨rfl, _, _⟩; exact ⟨hp1, hp1le⟩
                · simp [hfit] at h
            · simp only [h4, ↓reduceIte] at h
              by_cases h5 : mt = 5
              · simp only [h5, ↓reduceIte] at h
                by_cases hv0 : val = 0
                · simp only [hv0, ↓reduceIte] at h
                  cases hp : cborPopFrames bs p1 stk <;> simp [hp] at h
                  rcases h with ⟨rfl, _, _⟩; exact ⟨hp1, hp1le⟩
                · simp only [hv0, ↓reduceIte] at h
                  by_cases hfit : val ≤ (bs.length - p1) / 2 ∧ stk.length < maxDepth
                  · simp [hfit] at h; rcases h with ⟨rfl, _, _⟩; exact ⟨hp1, hp1le⟩
                  · simp [hfit] at h
              · simp only [h5, ↓reduceIte] at h
                by_cases h6 : mt = 6
                · simp only [h6, ↓reduceIte] at h
                  by_cases hfit : p1 < bs.length ∧ stk.length < maxDepth
                  · simp [hfit] at h; rcases h with ⟨rfl, _, _⟩; exact ⟨hp1, hp1le⟩
                  · simp [hfit] at h
                · simp [h6] at h

theorem cborRunDet_fuel_irrel (maxDepth : Nat) (bs : List UInt8)
    (pos : Nat) (stk : List CborFrame) (f1 f2 : Nat)
    (hle : pos ≤ bs.length) (hf1 : bs.length - pos + 1 ≤ f1) (hf2 : bs.length - pos + 1 ≤ f2) :
    cborRunDet maxDepth bs f1 pos stk = cborRunDet maxDepth bs f2 pos stk := by
  have _ := hle
  match f1, f2 with
  | 0, _ => exact absurd hf1 (Nat.not_le.mpr (Nat.succ_pos _))
  | _, 0 => exact absurd hf2 (Nat.not_le.mpr (Nat.succ_pos _))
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
              have hsub : bs.length - pos' + 1 ≤ bs.length - pos := by
                have hlt : bs.length - pos' < bs.length - pos :=
                  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le hgt hle') hgt
                exact hlt
              exact cborRunDet_fuel_irrel maxDepth bs pos' stk' f1 f2 hle'
                (Nat.le_trans hsub (Nat.le_of_succ_le_succ hf1))
                (Nat.le_trans hsub (Nat.le_of_succ_le_succ hf2))
termination_by f1

end

/-! ## Declarative CBOR Grammar Bridge (`cborValidDetDepth` ↔ `CborDetItemD` / `CborDetItem`) -/

@[expose] public section

mutual

/-- Depth-bounded structural specification of an RFC 8949 §4.2.1 deterministic CBOR
item occupying prefix `bs.take len` using at most `d` active container frames
(empty arrays/maps require `0` frames, matching `cborValidDetDepth`). -/
inductive CborDetItemD : Nat → List UInt8 → Nat → Prop where
  | prim (d : Nat) (bs : List UInt8) (mt val p1 : Nat) :
      (mt == 0 || mt == 1 || mt == 7) = true → cborDecodeDetHeadAt bs 0 = some (mt, val, p1) →
      CborDetItemD d bs p1
  | bstr (d : Nat) (bs : List UInt8) (len p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (2, len, p1) → p1 + len ≤ bs.length →
      CborDetItemD d bs (p1 + len)
  | tstr (d : Nat) (bs : List UInt8) (len p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (3, len, p1) → p1 + len ≤ bs.length →
      validUtf8 (sliceRange bs p1 (p1 + len)) = true → CborDetItemD d bs (p1 + len)
  | arr0 (d : Nat) (bs : List UInt8) (p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (4, 0, p1) → CborDetItemD d bs p1
  | arr (d : Nat) (bs : List UInt8) (cnt p1 endPos : Nat) :
      0 < cnt → cborDecodeDetHeadAt bs 0 = some (4, cnt, p1) →
      CborDetSeqD d (bs.drop p1) cnt (endPos - p1) → p1 ≤ endPos → CborDetItemD (d + 1) bs endPos
  | map0 (d : Nat) (bs : List UInt8) (p1 : Nat) :
      cborDecodeDetHeadAt bs 0 = some (5, 0, p1) → CborDetItemD d bs p1
  | map (d : Nat) (bs : List UInt8) (cnt p1 endPos : Nat) :
      0 < cnt → cborDecodeDetHeadAt bs 0 = some (5, cnt, p1) →
      CborDetMapD d (bs.drop p1) cnt none (endPos - p1) → p1 ≤ endPos →
      CborDetItemD (d + 1) bs endPos
  | tag (d : Nat) (bs : List UInt8) (tval p1 innerLen : Nat) :
      cborDecodeDetHeadAt bs 0 = some (6, tval, p1) → CborDetItemD d (bs.drop p1) innerLen →
      CborDetItemD (d + 1) bs (p1 + innerLen)

/-- Depth-bounded sequence of `cnt` contiguous deterministic CBOR items occupying `totLen` bytes. -/
inductive CborDetSeqD : Nat → List UInt8 → Nat → Nat → Prop where
  | nil (d : Nat) (bs : List UInt8) : CborDetSeqD d bs 0 0
  | cons (d : Nat) (bs : List UInt8) (cnt len1 lenRest : Nat) :
      CborDetItemD d bs len1 → CborDetSeqD d (bs.drop len1) cnt lenRest →
      CborDetSeqD d bs (cnt + 1) (len1 + lenRest)

/-- Depth-bounded map of `cnt` key-value pairs with strictly increasing bytewise lex keys. -/
inductive CborDetMapD : Nat → List UInt8 → Nat → Option (List UInt8) → Nat → Prop where
  | nil (d : Nat) (bs : List UInt8) (prev : Option (List UInt8)) : CborDetMapD d bs 0 prev 0
  | cons (d : Nat) (bs : List UInt8) (cnt : Nat) (prev : Option (List UInt8)) (lk lv lrest : Nat) :
      CborDetItemD d bs lk →
      (match prev with | none => True | some pk => cborLexLt pk (bs.take lk) = true) →
      CborDetItemD d (bs.drop lk) lv →
      CborDetMapD d (bs.drop (lk + lv)) cnt (some (bs.take lk)) lrest →
      CborDetMapD d bs (cnt + 1) prev (lk + lv + lrest)

end

end

public section

private theorem sliceRange_drop (bs : List UInt8) (pos a b : Nat) :
    sliceRange (bs.drop pos) a b = sliceRange bs (pos + a) (pos + b) := by
  simp only [sliceRange, List.drop_drop, Nat.add_sub_add_left]

private theorem some_triple_shift_iff (pos a b c mt val d : Nat) :
    (some (a, b, pos + c) = some (mt, val, pos + d)) ↔ (some (a, b, c) = some (mt, val, d)) := by
  simp only [Option.some.injEq, Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h2, by omega⟩

private theorem cborDecodeDetHeadAt_drop (bs : List UInt8) (pos mt val d : Nat) :
    cborDecodeDetHeadAt bs pos = some (mt, val, pos + d) ↔
    cborDecodeDetHeadAt (bs.drop pos) 0 = some (mt, val, d) := by
  unfold cborDecodeDetHeadAt
  by_cases hlt : pos < bs.length
  · have hlt0 : 0 < (bs.drop pos).length := by simp; omega
    simp only [dite_eq_left hlt, dite_eq_left hlt0, List.getElem_drop, Nat.add_zero]
    by_cases hai : bs[pos].toNat % 32 < 24
    · simp only [hai, ↓reduceIte]; exact some_triple_shift_iff pos _ _ 1 mt val d
    · simp only [hai, ↓reduceIte]
      by_cases hai27 : bs[pos].toNat % 32 ≤ 27
      · simp only [hai27, ↓reduceIte]
        have hlen : (pos + 1 + cborArgBytes (bs[pos].toNat % 32) ≤ bs.length) ↔
            (1 + cborArgBytes (bs[pos].toNat % 32) ≤ (bs.drop pos).length) := by simp; omega
        by_cases hb : pos + 1 + cborArgBytes (bs[pos].toNat % 32) ≤ bs.length
        · have hb0 := hlen.mp hb
          simp only [hb, Nat.zero_add, hb0, ↓reduceIte]
          have hsl : sliceRange (bs.drop pos) 1 (1 + cborArgBytes (bs[pos].toNat % 32)) =
              sliceRange bs (pos + 1) (pos + 1 + cborArgBytes (bs[pos].toNat % 32)) := by
            rw [sliceRange_drop]; simp [Nat.add_assoc]
          rw [hsl]
          have hsh : ∀ {a b c : Nat},
              (some (a, b, pos + 1 + c) = some (mt, val, pos + d)) ↔
              (some (a, b, 1 + c) = some (mt, val, d)) := by
            intro a b c; rw [Nat.add_assoc]; exact some_triple_shift_iff pos a b (1 + c) mt val d
          by_cases hm7 : (bs[pos].toNat / 32 == 7) = true
          · simp only [hm7, ↓reduceIte]
            by_cases h24 : (bs[pos].toNat % 32 == 24) = true
            · simp only [h24, ↓reduceIte]; split <;> first | exact hsh | simp
            · simp only [h24, Bool.false_eq_true, ↓reduceIte]
              by_cases h25 : (bs[pos].toNat % 32 == 25) = true
              · simp only [h25, ↓reduceIte]; split <;> first | exact hsh | simp
              · simp only [h25, Bool.false_eq_true, ↓reduceIte]
                by_cases h26 : (bs[pos].toNat % 32 == 26) = true
                · simp only [h26, ↓reduceIte]; split <;> first | exact hsh | simp
                · simp only [h26, Bool.false_eq_true, ↓reduceIte]
                  split <;> first | exact hsh | simp
          · simp only [hm7, Bool.false_eq_true, ↓reduceIte]; split <;> first | exact hsh | simp
        · have hb0 : ¬ (1 + cborArgBytes (bs[pos].toNat % 32) ≤ (bs.drop pos).length) :=
            fun h => hb (hlen.mpr h)
          simp only [hb, Nat.zero_add, hb0, ↓reduceIte]; simp
      · simp [hai27]
  · have hlt0 : ¬ 0 < (bs.drop pos).length := by simp; omega
    simp only [dite_eq_right hlt, dite_eq_right hlt0]; simp

private theorem cborDecodeDetHeadAt_to_drop {bs : List UInt8} {pos mt val p1 : Nat}
    (h : cborDecodeDetHeadAt bs pos = some (mt, val, p1)) :
    pos < p1 ∧ p1 ≤ bs.length ∧ cborDecodeDetHeadAt (bs.drop pos) 0 = some (mt, val, p1 - pos) := by
  have hlt := cborDecodeDetHeadAt_pos_lt h
  obtain ⟨_, _, _, _, _, hgt, hle⟩ := cborDecodeDetHeadAt_spec hlt h
  refine ⟨hgt, hle, (cborDecodeDetHeadAt_drop bs pos mt val (p1 - pos)).mp ?_⟩
  rwa [Nat.add_sub_cancel' (Nat.le_of_lt hgt)]

private theorem cborDecodeDetHeadAt_of_drop {bs : List UInt8} {pos mt val d : Nat}
    (h : cborDecodeDetHeadAt (bs.drop pos) 0 = some (mt, val, d)) :
    0 < d ∧ pos + d ≤ bs.length ∧ cborDecodeDetHeadAt bs pos = some (mt, val, pos + d) := by
  have hbs := (cborDecodeDetHeadAt_drop bs pos mt val d).mpr h
  have hlt := cborDecodeDetHeadAt_pos_lt hbs
  obtain ⟨_, _, _, _, _, hgt, hle⟩ := cborDecodeDetHeadAt_spec hlt hbs
  exact ⟨by omega, hle, hbs⟩

mutual
theorem CborDetItemD.toItem {d : Nat} {bs : List UInt8} {len : Nat} :
    CborDetItemD d bs len → CborDetItem bs len
  | .prim _ bs mt val p1 hmt hd => .prim bs mt val p1 hmt hd
  | .bstr _ bs len p1 hd hle => .bstr bs len p1 hd hle
  | .tstr _ bs len p1 hd hle hutf => .tstr bs len p1 hd hle hutf
  | .arr0 _ bs p1 hd =>
      .arr bs 0 p1 p1 hd (by simpa using CborDetSeq.nil (bs.drop p1)) (Nat.le_refl _)
  | .arr _ bs cnt p1 endPos _ hd hseq hle => .arr bs cnt p1 endPos hd hseq.toSeq hle
  | .map0 _ bs p1 hd =>
      .map bs 0 p1 p1 hd (by simpa using CborDetMap.nil (bs.drop p1) none) (Nat.le_refl _)
  | .map _ bs cnt p1 endPos _ hd hmap hle => .map bs cnt p1 endPos hd hmap.toMap hle
  | .tag _ bs tval p1 innerLen hd hinner => .tag bs tval p1 innerLen hd hinner.toItem
theorem CborDetSeqD.toSeq {d : Nat} {bs : List UInt8} {cnt totLen : Nat} :
    CborDetSeqD d bs cnt totLen → CborDetSeq bs cnt totLen
  | .nil _ bs => .nil bs
  | .cons _ bs cnt len1 lenRest h1 hrest => .cons bs cnt len1 lenRest h1.toItem hrest.toSeq
theorem CborDetMapD.toMap {d : Nat} {bs : List UInt8} {cnt : Nat}
    {prev : Option (List UInt8)} {totLen : Nat} :
    CborDetMapD d bs cnt prev totLen → CborDetMap bs cnt prev totLen
  | .nil _ bs prev => .nil bs prev
  | .cons _ bs cnt prev lk lv lrest hk hlex hv hrest =>
      .cons bs cnt prev lk lv lrest hk.toItem hlex hv.toItem hrest.toMap
end

mutual
theorem CborDetItemD.mono {d d' : Nat} {bs : List UInt8} {len : Nat}
    (hle : d ≤ d') : CborDetItemD d bs len → CborDetItemD d' bs len
  | .prim _ bs mt val p1 hmt hd => .prim d' bs mt val p1 hmt hd
  | .bstr _ bs len p1 hd hb => .bstr d' bs len p1 hd hb
  | .tstr _ bs len p1 hd hb hu => .tstr d' bs len p1 hd hb hu
  | .arr0 _ bs p1 hd => .arr0 d' bs p1 hd
  | .arr _ bs cnt p1 endPos hpos hd hseq hpe =>
      match d', hle with
      | d1 + 1, hle => .arr d1 bs cnt p1 endPos hpos hd (hseq.mono (Nat.le_of_succ_le_succ hle)) hpe
  | .map0 _ bs p1 hd => .map0 d' bs p1 hd
  | .map _ bs cnt p1 endPos hpos hd hmap hpe =>
      match d', hle with
      | d1 + 1, hle => .map d1 bs cnt p1 endPos hpos hd (hmap.mono (Nat.le_of_succ_le_succ hle)) hpe
  | .tag _ bs tval p1 innerLen hd hinner =>
      match d', hle with
      | d1 + 1, hle => .tag d1 bs tval p1 innerLen hd (hinner.mono (Nat.le_of_succ_le_succ hle))
theorem CborDetSeqD.mono {d d' : Nat} {bs : List UInt8} {cnt totLen : Nat}
    (hle : d ≤ d') : CborDetSeqD d bs cnt totLen → CborDetSeqD d' bs cnt totLen
  | .nil _ bs => .nil d' bs
  | .cons _ bs cnt len1 lenRest h1 hrest =>
      .cons d' bs cnt len1 lenRest (h1.mono hle) (hrest.mono hle)
theorem CborDetMapD.mono {d d' : Nat} {bs : List UInt8} {cnt : Nat}
    {prev : Option (List UInt8)} {totLen : Nat}
    (hle : d ≤ d') : CborDetMapD d bs cnt prev totLen → CborDetMapD d' bs cnt prev totLen
  | .nil _ bs prev => .nil d' bs prev
  | .cons _ bs cnt prev lk lv lrest hk hlex hv hrest =>
      .cons d' bs cnt prev lk lv lrest (hk.mono hle) hlex (hv.mono hle) (hrest.mono hle)
end

private theorem cborDetSeq_zero_len {bs : List UInt8} {tot : Nat}
    (h : CborDetSeq bs 0 tot) : tot = 0 := by cases h; rfl
private theorem cborDetMap_zero_len {bs : List UInt8} {prev : Option (List UInt8)} {tot : Nat}
    (h : CborDetMap bs 0 prev tot) : tot = 0 := by cases h; rfl
private theorem cborDetSeqD_zero_len {d : Nat} {bs : List UInt8} {tot : Nat}
    (h : CborDetSeqD d bs 0 tot) : tot = 0 := by cases h; rfl

mutual
private theorem cborDetItem_bounds_depth {bs : List UInt8} {len : Nat} :
    CborDetItem bs len → 0 < len ∧ len ≤ bs.length ∧ CborDetItemD (len - 1) bs len
  | .prim bs mt val p1 hmt hd => by
      obtain ⟨hgt, hle, _⟩ := cborDecodeDetHeadAt_to_drop hd
      exact ⟨hgt, hle, .prim (p1 - 1) bs mt val p1 hmt hd⟩
  | .bstr bs len p1 hd hle => by
      obtain ⟨hgt, _, _⟩ := cborDecodeDetHeadAt_to_drop hd
      exact ⟨by omega, hle, .bstr (p1 + len - 1) bs len p1 hd hle⟩
  | .tstr bs len p1 hd hle hutf => by
      obtain ⟨hgt, _, _⟩ := cborDecodeDetHeadAt_to_drop hd
      exact ⟨by omega, hle, .tstr (p1 + len - 1) bs len p1 hd hle hutf⟩
  | .arr bs cnt p1 endPos hd hseq hpe => by
      obtain ⟨hgt, hle1, _⟩ := cborDecodeDetHeadAt_to_drop hd
      obtain ⟨hcnt, htot, hseqD⟩ := cborDetSeq_bounds_depth hseq
      simp only [List.length_drop] at htot
      by_cases hc0 : cnt = 0
      · subst hc0; have heq : endPos = p1 := by have := cborDetSeq_zero_len hseq; omega
        subst endPos; exact ⟨hgt, hle1, .arr0 (p1 - 1) bs p1 hd⟩
      · have hstep := CborDetItemD.arr (endPos - p1 - 1) bs cnt p1 endPos
          (Nat.pos_of_ne_zero hc0) hd hseqD hpe
        exact ⟨by omega, by omega, hstep.mono (by omega)⟩
  | .map bs cnt p1 endPos hd hmap hpe => by
      obtain ⟨hgt, hle1, _⟩ := cborDecodeDetHeadAt_to_drop hd
      obtain ⟨hcnt, htot, hmapD⟩ := cborDetMap_bounds_depth hmap
      simp only [List.length_drop] at htot
      by_cases hc0 : cnt = 0
      · subst hc0; have heq : endPos = p1 := by have := cborDetMap_zero_len hmap; omega
        subst endPos; exact ⟨hgt, hle1, .map0 (p1 - 1) bs p1 hd⟩
      · have hstep := CborDetItemD.map (endPos - p1 - 1) bs cnt p1 endPos
          (Nat.pos_of_ne_zero hc0) hd hmapD hpe
        exact ⟨by omega, by omega, hstep.mono (by omega)⟩
  | .tag bs tval p1 innerLen hd hinner => by
      obtain ⟨hgt, hle1, _⟩ := cborDecodeDetHeadAt_to_drop hd
      obtain ⟨hinPos, hinLe, hinD⟩ := cborDetItem_bounds_depth hinner
      simp only [List.length_drop] at hinLe
      exact ⟨by omega, by omega,
        (CborDetItemD.tag (innerLen - 1) bs tval p1 innerLen hd hinD).mono (by omega)⟩
private theorem cborDetSeq_bounds_depth {bs : List UInt8} {cnt totLen : Nat} :
    CborDetSeq bs cnt totLen →
    cnt ≤ totLen ∧ totLen ≤ bs.length ∧ CborDetSeqD (totLen - 1) bs cnt totLen
  | .nil bs => ⟨Nat.zero_le _, Nat.zero_le _, .nil 0 bs⟩
  | .cons bs cnt len1 lenRest h1 hrest => by
      obtain ⟨h1pos, h1le, h1D⟩ := cborDetItem_bounds_depth h1
      obtain ⟨hcnt, hrle, hrD⟩ := cborDetSeq_bounds_depth hrest
      simp only [List.length_drop] at hrle
      exact ⟨by omega, by omega, .cons (len1 + lenRest - 1) bs cnt len1 lenRest
        (h1D.mono (by omega)) (hrD.mono (by omega))⟩
private theorem cborDetMap_bounds_depth {bs : List UInt8} {cnt : Nat}
    {prev : Option (List UInt8)} {totLen : Nat} :
    CborDetMap bs cnt prev totLen →
    2 * cnt ≤ totLen ∧ totLen ≤ bs.length ∧ CborDetMapD (totLen - 1) bs cnt prev totLen
  | .nil bs prev => ⟨Nat.zero_le _, Nat.zero_le _, .nil 0 bs prev⟩
  | .cons bs cnt prev lk lv lrest hk hlex hv hrest => by
      obtain ⟨hkpos, hkle, hkD⟩ := cborDetItem_bounds_depth hk
      obtain ⟨hvpos, hvle, hvD⟩ := cborDetItem_bounds_depth hv
      obtain ⟨hcnt, hrle, hrD⟩ := cborDetMap_bounds_depth hrest
      simp only [List.length_drop] at hvle hrle
      exact ⟨by omega, by omega, .cons (lk + lv + lrest - 1) bs cnt prev lk lv lrest
        (hkD.mono (by omega)) hlex (hvD.mono (by omega)) (hrD.mono (by omega))⟩
end

theorem CborDetItem.bounds {bs : List UInt8} {len : Nat} (h : CborDetItem bs len) :
    0 < len ∧ len ≤ bs.length := let r := cborDetItem_bounds_depth h; ⟨r.1, r.2.1⟩
theorem CborDetItem.toItemD {bs : List UInt8} {len : Nat} (h : CborDetItem bs len) :
    CborDetItemD (len - 1) bs len := (cborDetItem_bounds_depth h).2.2

private theorem cborPopFrames_length_le (bs : List UInt8) (pos : Nat) :
    ∀ {stk stk' : List CborFrame}, cborPopFrames bs pos stk = some stk' → stk'.length ≤ stk.length
  | [], _, h => by simp [cborPopFrames] at h; subst h; exact Nat.le_refl _
  | fr :: rest, stk', h => by
      unfold cborPopFrames at h; split at h
      · split at h
        · exact Nat.le_trans (cborPopFrames_length_le bs pos h) (Nat.le_succ _)
        · cases h; exact Nat.le_refl _
      · split at h
        · cases h; exact Nat.le_refl _
        · split at h
          · dsimp only at h; split at h <;> cases h; exact Nat.le_refl _
          · split at h
            · exact Nat.le_trans (cborPopFrames_length_le bs pos h) (Nat.le_succ _)
            · cases h; exact Nat.le_refl _

/-- Remaining deterministic CBOR structure expected after an item finishes at `endPos`
with open frame stack `stk`. -/
private def CborAfterPop (maxDepth : Nat) (bs : List UInt8) : Nat → List CborFrame → Prop
  | endPos, [] => endPos = bs.length
  | endPos, fr :: rest =>
      let d := maxDepth - (fr :: rest).length
      if fr.kind == cborFrmArr then
        ∃ e, endPos ≤ e ∧ CborDetSeqD d (bs.drop endPos) (fr.rem - 1) (e - endPos) ∧
          CborAfterPop maxDepth bs e rest
      else if fr.kind == cborFrmMapKeyFirst then
        ∃ lv e, endPos + lv ≤ e ∧ CborDetItemD d (bs.drop endPos) lv ∧
          CborDetMapD d (bs.drop (endPos + lv)) (fr.rem - 1)
            (some (sliceRange bs fr.curStart endPos)) (e - (endPos + lv)) ∧
          CborAfterPop maxDepth bs e rest
      else if fr.kind == cborFrmMapKeyNext then
        cborLexLt (sliceRange bs fr.prevStart fr.prevEnd)
          (sliceRange bs fr.curStart endPos) = true ∧
        ∃ lv e, endPos + lv ≤ e ∧ CborDetItemD d (bs.drop endPos) lv ∧
          CborDetMapD d (bs.drop (endPos + lv)) (fr.rem - 1)
            (some (sliceRange bs fr.curStart endPos)) (e - (endPos + lv)) ∧
          CborAfterPop maxDepth bs e rest
      else
        ∃ e, endPos ≤ e ∧ CborDetMapD d (bs.drop endPos) (fr.rem - 1)
          (some (sliceRange bs fr.prevStart fr.prevEnd)) (e - endPos) ∧
          CborAfterPop maxDepth bs e rest

private theorem cborAfterPop_mapVal {maxDepth : Nat} {bs : List UInt8} {p : Nat}
    {fr : CborFrame} {rest : List CborFrame} (hk : fr.kind = cborFrmMapVal)
    (h : CborAfterPop maxDepth bs p (fr :: rest)) :
    ∃ e, p ≤ e ∧
      CborDetMapD (maxDepth - (rest.length + 1)) (bs.drop p) (fr.rem - 1)
        (some (sliceRange bs fr.prevStart fr.prevEnd)) (e - p) ∧
      CborAfterPop maxDepth bs e rest := by
  unfold CborAfterPop at h
  simp only [hk, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, cborFrmMapVal,
    beq_iff_eq, List.length_cons, show (3 = 0) ↔ False by decide,
    show (3 = 1) ↔ False by decide, show (3 = 2) ↔ False by decide, ↓reduceIte] at h
  exact h

private theorem cborPopFrames_sound {maxDepth : Nat} {bs : List UInt8} {p : Nat} :
    ∀ {stk stk' : List CborFrame},
      cborPopFrames bs p stk = some stk' →
      ((stk' = [] → p = bs.length) ∧
       (stk' ≠ [] → ∃ e, p ≤ e ∧
          CborDetItemD (maxDepth - stk'.length) (bs.drop p) (e - p) ∧
          CborAfterPop maxDepth bs e stk')) →
      CborAfterPop maxDepth bs p stk
  | [], stk', hpop, hnext => by simp [cborPopFrames] at hpop; subst hpop; exact hnext.1 rfl
  | fr :: rest, stk', hpop, hnext => by
      unfold cborPopFrames at hpop; unfold CborAfterPop
      by_cases hk0 : (fr.kind == cborFrmArr) = true
      · simp only [hk0, ↓reduceIte] at hpop ⊢
        by_cases hr : fr.rem ≤ 1
        · simp only [hr, ↓reduceIte] at hpop
          exact ⟨p, Nat.le_refl _,
            by rw [show fr.rem - 1 = 0 by omega, Nat.sub_self]; exact .nil _ _,
            cborPopFrames_sound hpop hnext⟩
        · simp only [hr, ↓reduceIte, Option.some.injEq] at hpop; subst hpop
          obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
          unfold CborAfterPop at ha1; simp only [hk0, ↓reduceIte, List.length_cons] at ha1 hit1
          obtain ⟨e2, h12, hseq2, ha2⟩ := ha1
          have hseq := CborDetSeqD.cons (maxDepth - (rest.length + 1)) (bs.drop p)
            (fr.rem - 1 - 1) (e1 - p) (e2 - e1) hit1
            (by rw [List.drop_drop, Nat.add_sub_cancel' hp1]; exact hseq2)
          rw [show (fr.rem - 1 - 1) + 1 = fr.rem - 1 by omega,
            show (e1 - p) + (e2 - e1) = e2 - p by omega] at hseq
          exact ⟨e2, by omega, hseq, ha2⟩
      · simp only [hk0, Bool.false_eq_true, ↓reduceIte] at hpop ⊢
        by_cases hk1 : (fr.kind == cborFrmMapKeyFirst) = true
        · simp only [hk1, ↓reduceIte, Option.some.injEq] at hpop ⊢; subst hpop
          obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
          obtain ⟨e2, h12, hmap2, ha2⟩ := cborAfterPop_mapVal rfl ha1
          refine ⟨e1 - p, e2, by omega, by simpa using hit1, ?_, ha2⟩
          rw [Nat.add_sub_cancel' hp1]; exact hmap2
        · simp only [hk1, Bool.false_eq_true, ↓reduceIte] at hpop ⊢
          by_cases hk2 : (fr.kind == cborFrmMapKeyNext) = true
          · simp only [hk2, ↓reduceIte] at hpop ⊢
            by_cases hlex : cborLexLt (sliceRange bs fr.prevStart fr.prevEnd)
                (sliceRange bs fr.curStart p) = true
            · simp only [hlex, ↓reduceIte, Option.some.injEq] at hpop; subst hpop
              obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
              obtain ⟨e2, h12, hmap2, ha2⟩ := cborAfterPop_mapVal rfl ha1
              refine ⟨hlex, e1 - p, e2, by omega, by simpa using hit1, ?_, ha2⟩
              rw [Nat.add_sub_cancel' hp1]; exact hmap2
            · simp [hlex] at hpop
          · simp only [hk2, Bool.false_eq_true, ↓reduceIte] at hpop ⊢
            by_cases hr : fr.rem ≤ 1
            · simp only [hr, ↓reduceIte] at hpop
              exact ⟨p, Nat.le_refl _,
                by rw [show fr.rem - 1 = 0 by omega, Nat.sub_self]; exact .nil _ _ _,
                cborPopFrames_sound hpop hnext⟩
            · simp only [hr, ↓reduceIte, Option.some.injEq] at hpop; subst hpop
              obtain ⟨e1, hp1, hit1, ha1⟩ := hnext.2 (by simp)
              unfold CborAfterPop at ha1
              simp only [cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, beq_iff_eq,
                List.length_cons, show (2 = 0) ↔ False by decide,
                show (2 = 1) ↔ False by decide, ↓reduceIte] at ha1 hit1
              obtain ⟨hlex, lv, e2, h12, hv, hmap2, ha2⟩ := ha1
              have hsl : (bs.drop p).take (e1 - p) = sliceRange bs p e1 := rfl
              have hmap := CborDetMapD.cons (maxDepth - (rest.length + 1)) (bs.drop p)
                (fr.rem - 1 - 1) (some (sliceRange bs fr.prevStart fr.prevEnd))
                (e1 - p) lv (e2 - (e1 + lv)) hit1 (by rwa [hsl])
                (by rw [List.drop_drop, Nat.add_sub_cancel' hp1]; exact hv)
                (by rw [List.drop_drop, show p + (e1 - p + lv) = e1 + lv by omega, hsl]
                    exact hmap2)
              rw [show (fr.rem - 1 - 1) + 1 = fr.rem - 1 by omega,
                show (e1 - p) + lv + (e2 - (e1 + lv)) = e2 - p by omega] at hmap
              exact ⟨e2, by omega, hmap, ha2⟩

private theorem cborRunDet_sound {maxDepth : Nat} {bs : List UInt8} :
    ∀ {fuel pos : Nat} {stk : List CborFrame},
      stk.length ≤ maxDepth →
      cborRunDet maxDepth bs fuel pos stk = true →
      ∃ endPos, pos ≤ endPos ∧
        CborDetItemD (maxDepth - stk.length) (bs.drop pos) (endPos - pos) ∧
        CborAfterPop maxDepth bs endPos stk
  | 0, _, _, _, h => by simp [cborRunDet] at h
  | fuel + 1, pos, stk, hdep, h => by
      unfold cborRunDet at h
      cases hst : cborStepDet maxDepth bs pos stk with
      | none => simp [hst] at h
      | some res =>
          rcases res with ⟨pos', stk', fin⟩
          simp only [hst] at h
          have finishPop : ∀ p,
              (match cborPopFrames bs p stk with
                | none => none | some s' => some (p, s', s'.isEmpty)) =
                some (pos', stk', fin) →
              CborAfterPop maxDepth bs p stk := by
            intro p hmatch
            cases hpop : cborPopFrames bs p stk with
            | none => simp [hpop] at hmatch
            | some s' =>
                simp only [hpop, Option.some.injEq, Prod.mk.injEq] at hmatch
                rcases hmatch with ⟨rfl, rfl, rfl⟩
                refine cborPopFrames_sound hpop ⟨fun hs0 => by subst hs0; simp at h; exact h,
                  fun hne => ?_⟩
                have hf : s'.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
                simp only [hf] at h
                exact cborRunDet_sound (Nat.le_trans (cborPopFrames_length_le bs _ hpop) hdep) h
          unfold cborStepDet at hst
          cases hd : cborDecodeDetHeadAt bs pos with
          | none => simp [hd] at hst
          | some tr =>
              rcases tr with ⟨mt, val, p1⟩; simp only [hd] at hst
              obtain ⟨hgt, hle1, hd0⟩ := cborDecodeDetHeadAt_to_drop hd
              by_cases hprim : (mt == 0 || mt == 1 || mt == 7) = true
              · simp only [hprim, ↓reduceIte] at hst
                exact ⟨p1, Nat.le_of_lt hgt, .prim _ _ mt val (p1 - pos) hprim hd0,
                  finishPop p1 hst⟩
              · simp only [hprim, Bool.false_eq_true, ↓reduceIte] at hst
                by_cases h2 : (mt == 2) = true
                · have hm2 := beq_iff_eq.mp h2; subst hm2; simp only [h2, ↓reduceIte] at hst
                  split at hst
                  · next hfit =>
                    refine ⟨p1 + val, by omega, ?_, finishPop (p1 + val) hst⟩
                    rw [show p1 + val - pos = (p1 - pos) + val by omega]
                    exact .bstr _ _ val (p1 - pos) hd0 (by simp; omega)
                  · cases hst
                · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hst
                  by_cases h3 : (mt == 3) = true
                  · have hm3 := beq_iff_eq.mp h3; subst hm3; simp only [h3, ↓reduceIte] at hst
                    split at hst
                    · next hfit =>
                      split at hst
                      · next hu =>
                        refine ⟨p1 + val, by omega, ?_, finishPop (p1 + val) hst⟩
                        rw [show p1 + val - pos = (p1 - pos) + val by omega]
                        refine .tstr _ _ val (p1 - pos) hd0 (by simp; omega) ?_
                        rw [sliceRange_drop, show pos + (p1 - pos) = p1 by omega,
                          show pos + (p1 - pos + val) = p1 + val by omega]
                        exact hu
                      · cases hst
                    · cases hst
                  · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hst
                    by_cases h4 : (mt == 4) = true
                    · have hm4 := beq_iff_eq.mp h4; subst hm4; simp only [h4, ↓reduceIte] at hst
                      by_cases hv0 : (val == 0) = true
                      · have hv := beq_iff_eq.mp hv0; subst hv; simp only [hv0, ↓reduceIte] at hst
                        exact ⟨p1, Nat.le_of_lt hgt, .arr0 _ _ (p1 - pos) hd0, finishPop p1 hst⟩
                      · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hst
                        split at hst
                        · next hok =>
                          simp only [Option.some.injEq, Prod.mk.injEq] at hst
                          rcases hst with ⟨rfl, rfl, rfl⟩
                          have hvalPos : 0 < val := Nat.pos_of_ne_zero fun e => by simp [e] at hv0
                          have hstkLt := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
                          obtain ⟨e1, hp1e1, hit1, ha1⟩ := cborRunDet_sound (by simp; omega) h
                          unfold CborAfterPop at ha1
                          simp only [cborFrmArr, beq_self_eq_true, ↓reduceIte] at ha1
                          obtain ⟨e2, h12, hseq2, ha2⟩ := ha1
                          have hseq := CborDetSeqD.cons (maxDepth - (stk.length + 1)) (bs.drop p1)
                            (val - 1) (e1 - p1) (e2 - e1) (by simpa using hit1)
                            (by rw [List.drop_drop, Nat.add_sub_cancel' hp1e1]; exact hseq2)
                          rw [show (val - 1) + 1 = val by omega,
                            show (e1 - p1) + (e2 - e1) = e2 - p1 by omega] at hseq
                          have hitem := CborDetItemD.arr (maxDepth - (stk.length + 1))
                            (bs.drop pos) val (p1 - pos) (e2 - pos) hvalPos hd0
                            (by rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt),
                                  show e2 - pos - (p1 - pos) = e2 - p1 by omega]; exact hseq)
                            (by omega)
                          rw [show maxDepth - (stk.length + 1) + 1 = maxDepth - stk.length by omega]
                            at hitem
                          exact ⟨e2, by omega, hitem, ha2⟩
                        · cases hst
                    · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hst
                      by_cases h5 : (mt == 5) = true
                      · have hm5 := beq_iff_eq.mp h5; subst hm5; simp only [h5, ↓reduceIte] at hst
                        by_cases hv0 : (val == 0) = true
                        · have hv := beq_iff_eq.mp hv0; subst hv; simp only [hv0, ↓reduceIte] at hst
                          exact ⟨p1, Nat.le_of_lt hgt, .map0 _ _ (p1 - pos) hd0, finishPop p1 hst⟩
                        · simp only [hv0, Bool.false_eq_true, ↓reduceIte] at hst
                          split at hst
                          · next hok =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hst
                            rcases hst with ⟨rfl, rfl, rfl⟩
                            have hvalPos : 0 < val := Nat.pos_of_ne_zero fun e => by simp [e] at hv0
                            have hstkLt := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
                            obtain ⟨e1, hp1e1, hit1, ha1⟩ := cborRunDet_sound (by simp; omega) h
                            unfold CborAfterPop at ha1
                            simp only [cborFrmArr, cborFrmMapKeyFirst, beq_iff_eq,
                              show (1 = 0) ↔ False by decide, ↓reduceIte] at ha1
                            obtain ⟨lv, e2, h12, hv, hmap2, ha2⟩ := ha1
                            have hsl : (bs.drop p1).take (e1 - p1) = sliceRange bs p1 e1 := rfl
                            have hmap := CborDetMapD.cons (maxDepth - (stk.length + 1)) (bs.drop p1)
                              (val - 1) none (e1 - p1) lv (e2 - (e1 + lv))
                              (by simpa using hit1) trivial
                              (by rw [List.drop_drop, Nat.add_sub_cancel' hp1e1]; exact hv)
                              (by rw [List.drop_drop,
                                    show p1 + (e1 - p1 + lv) = e1 + lv by omega, hsl]; exact hmap2)
                            rw [show (val - 1) + 1 = val by omega,
                              show (e1 - p1) + lv + (e2 - (e1 + lv)) = e2 - p1 by omega] at hmap
                            have hitem := CborDetItemD.map (maxDepth - (stk.length + 1))
                              (bs.drop pos) val (p1 - pos) (e2 - pos) hvalPos hd0
                              (by rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt),
                                    show e2 - pos - (p1 - pos) = e2 - p1 by omega]; exact hmap)
                              (by omega)
                            rw [show maxDepth - (stk.length + 1) + 1 =
                                maxDepth - stk.length by omega] at hitem
                            exact ⟨e2, by omega, hitem, ha2⟩
                          · cases hst
                      · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hst
                        by_cases h6 : (mt == 6) = true
                        · have hm6 := beq_iff_eq.mp h6; subst hm6; simp only [h6, ↓reduceIte] at hst
                          split at hst
                          · next hok =>
                            simp only [Option.some.injEq, Prod.mk.injEq] at hst
                            rcases hst with ⟨rfl, rfl, rfl⟩
                            have hstkLt := of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
                            obtain ⟨e1, hp1e1, hit1, ha1⟩ := cborRunDet_sound (by simp; omega) h
                            unfold CborAfterPop at ha1
                            simp only [cborFrmArr, beq_self_eq_true, ↓reduceIte] at ha1
                            obtain ⟨e2, h12, hseq2, ha2⟩ := ha1
                            have he2 : e2 = e1 := by have := cborDetSeqD_zero_len hseq2; omega
                            subst e2
                            have hitem := CborDetItemD.tag (maxDepth - (stk.length + 1))
                              (bs.drop pos) val (p1 - pos) (e1 - p1) hd0
                              (by rw [List.drop_drop, Nat.add_sub_cancel' (Nat.le_of_lt hgt)]
                                  simpa using hit1)
                            rw [show (p1 - pos) + (e1 - p1) = e1 - pos by omega,
                              show maxDepth - (stk.length + 1) + 1 =
                                maxDepth - stk.length by omega] at hitem
                            exact ⟨e1, by omega, hitem, ha2⟩
                          · cases hst
                        · simp [h6] at hst

/-- Continuation condition after completing a CBOR item at position `p` with stack `stk`. -/
private def CborContRun (maxDepth : Nat) (bs : List UInt8) (p : Nat)
    (stk : List CborFrame) : Prop :=
  match cborPopFrames bs p stk with
  | none => False
  | some [] => p = bs.length
  | some stk' => cborRunDet maxDepth bs (bs.length - p + 1) p stk' = true

private theorem cborRunDet_step_cont {maxDepth : Nat} {bs : List UInt8}
    {pos p : Nat} {stk : List CborFrame}
    (hstep : cborStepDet maxDepth bs pos stk =
      match cborPopFrames bs p stk with
      | none => none | some stk' => some (p, stk', stk'.isEmpty))
    (hgt : pos < p) (hle : p ≤ bs.length) (hcont : CborContRun maxDepth bs p stk) :
    cborRunDet maxDepth bs (bs.length - pos + 1) pos stk = true := by
  unfold cborRunDet; rw [hstep]; unfold CborContRun at hcont
  cases hp : cborPopFrames bs p stk with
  | none => simp [hp] at hcont
  | some stk' =>
      simp only [hp] at hcont ⊢
      cases stk' with
      | nil => simp [hcont]
      | cons fr rest =>
          simp only [List.isEmpty_cons]
          rw [cborRunDet_fuel_irrel maxDepth bs p (fr :: rest)
            (bs.length - pos) (bs.length - p + 1) hle (by omega) (Nat.le_refl _)]
          exact hcont
private theorem cborRunDet_step_push {maxDepth : Nat} {bs : List UInt8}
    {pos p1 : Nat} {stk stk' : List CborFrame} (hgt : pos < p1) (hle : p1 ≤ bs.length)
    (hnext : cborRunDet maxDepth bs (bs.length - p1 + 1) p1 stk' = true)
    (hstep : cborStepDet maxDepth bs pos stk = some (p1, stk', false)) :
    cborRunDet maxDepth bs (bs.length - pos + 1) pos stk = true := by
  unfold cborRunDet; rw [hstep]; dsimp only
  rw [cborRunDet_fuel_irrel maxDepth bs p1 stk'
    (bs.length - pos) (bs.length - p1 + 1) hle (by omega) (Nat.le_refl _)]
  exact hnext
mutual
private theorem cborDetItemD_runDet {maxDepth : Nat} {bs : List UInt8}
    {d : Nat} {xs : List UInt8} {len : Nat} (h : CborDetItemD d xs len) :
    ∀ {pos : Nat} {stk : List CborFrame},
      xs = bs.drop pos → pos ≤ bs.length → stk.length + d ≤ maxDepth →
      CborContRun maxDepth bs (pos + len) stk →
      cborRunDet maxDepth bs (bs.length - pos + 1) pos stk = true := by
  intro pos stk hxs hpos hdep hcont
  match h with
  | .prim _ _ mt val p1 hmt hd =>
      subst hxs; obtain ⟨hp1pos, hle, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      exact cborRunDet_step_cont (p := pos + p1) (by simp [cborStepDet, hdbs, hmt])
        (by omega) hle hcont
  | .bstr _ _ blen p1 hd hble =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      simp only [List.length_drop] at hble
      exact cborRunDet_step_cont (p := pos + p1 + blen)
        (by simp [cborStepDet, hdbs, show blen ≤ bs.length - (pos + p1) by omega])
        (by omega) (by omega) (by simpa [Nat.add_assoc] using hcont)
  | .tstr _ _ tlen p1 hd htle hutf =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      simp only [List.length_drop] at htle; rw [sliceRange_drop] at hutf
      exact cborRunDet_step_cont (p := pos + p1 + tlen)
        (by simp [cborStepDet, hdbs, show tlen ≤ bs.length - (pos + p1) by omega,
              Nat.add_assoc, hutf])
        (by omega) (by omega) (by simpa [Nat.add_assoc] using hcont)
  | .arr0 _ _ p1 hd =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      exact cborRunDet_step_cont (p := pos + p1) (by simp [cborStepDet, hdbs]) (by omega) hle1 hcont
  | .arr _ _ cnt p1 endPos hcnt hd hseq hpe =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      have hcntNe : (cnt == 0) = false := beq_false_of_ne (Nat.ne_of_gt hcnt)
      obtain ⟨hcntLe, htotLe, _⟩ := cborDetSeq_bounds_depth hseq.toSeq
      simp only [List.length_drop, List.drop_drop] at htotLe
      exact cborRunDet_step_push (stk' := ⟨cborFrmArr, cnt, 0, 0, 0⟩ :: stk) (by omega) hle1
        (cborDetSeqD_runDet hseq hcnt (stk := stk) (by rw [List.drop_drop]) hle1 (by omega)
          (by rw [show pos + p1 + (endPos - p1) = pos + endPos by omega]; exact hcont))
        (by simp [cborStepDet, hdbs, hcntNe, show cnt ≤ bs.length - (pos + p1) by omega,
              show stk.length < maxDepth by omega])
  | .map0 _ _ p1 hd =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      exact cborRunDet_step_cont (p := pos + p1) (by simp [cborStepDet, hdbs]) (by omega) hle1 hcont
  | .map _ _ cnt p1 endPos hcnt hd hmap hpe =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      have hcntNe : (cnt == 0) = false := beq_false_of_ne (Nat.ne_of_gt hcnt)
      obtain ⟨hcntLe, htotLe, _⟩ := cborDetMap_bounds_depth hmap.toMap
      simp only [List.length_drop, List.drop_drop] at htotLe
      exact cborRunDet_step_push
        (stk' := ⟨cborFrmMapKeyFirst, cnt, 0, 0, pos + p1⟩ :: stk) (by omega) hle1
        (cborDetMapD_runDet hmap hcnt (stk := stk) (by rw [List.drop_drop]) hle1 (by omega)
          (Or.inl ⟨rfl, rfl⟩)
          (by rw [show pos + p1 + (endPos - p1) = pos + endPos by omega]; exact hcont))
        (by simp [cborStepDet, hdbs, hcntNe, show cnt ≤ (bs.length - (pos + p1)) / 2 by omega,
              show stk.length < maxDepth by omega])
  | .tag _ _ tval p1 innerLen hd hinner =>
      subst hxs; obtain ⟨hp1pos, hle1, hdbs⟩ := cborDecodeDetHeadAt_of_drop hd
      obtain ⟨hinPos, hinLe⟩ := hinner.toItem.bounds
      simp only [List.length_drop, List.drop_drop] at hinLe
      exact cborRunDet_step_push (stk' := ⟨cborFrmArr, 1, 0, 0, 0⟩ :: stk) (by omega) hle1
        (cborDetItemD_runDet hinner (stk := ⟨cborFrmArr, 1, 0, 0, 0⟩ :: stk)
          (by rw [List.drop_drop]) hle1 (by simp; omega)
          (by unfold CborContRun at hcont ⊢
              simpa [cborPopFrames, cborFrmArr, Nat.add_assoc] using hcont))
        (by simp [cborStepDet, hdbs, show pos + p1 < bs.length by omega,
              show stk.length < maxDepth by omega])
private theorem cborDetSeqD_runDet {maxDepth : Nat} {bs : List UInt8}
    {d : Nat} {xs : List UInt8} {cnt totLen : Nat}
    (h : CborDetSeqD d xs cnt totLen) (hcnt : 0 < cnt) :
    ∀ {pos : Nat} {stk : List CborFrame},
      xs = bs.drop pos → pos ≤ bs.length → stk.length + d < maxDepth →
      CborContRun maxDepth bs (pos + totLen) stk →
      cborRunDet maxDepth bs (bs.length - pos + 1) pos
        (⟨cborFrmArr, cnt, 0, 0, 0⟩ :: stk) = true := by
  intro pos stk hxs hpos hdep hcont
  match h with
  | .nil _ _ => omega
  | .cons _ _ cnt' len1 lenRest h1 hrest =>
      subst hxs; obtain ⟨h1pos, h1le⟩ := h1.toItem.bounds; simp only [List.length_drop] at h1le
      refine cborDetItemD_runDet h1 rfl hpos (by simp; omega) ?_
      cases cnt' with
      | zero =>
          cases hrest with
          | nil => unfold CborContRun at hcont ⊢; simpa [cborPopFrames, cborFrmArr] using hcont
      | succ k =>
          unfold CborContRun
          rw [show cborPopFrames bs (pos + len1) (⟨cborFrmArr, k + 1 + 1, 0, 0, 0⟩ :: stk) =
              some (⟨cborFrmArr, k + 1, 0, 0, 0⟩ :: stk) by simp [cborPopFrames, cborFrmArr]]
          exact cborDetSeqD_runDet hrest (Nat.succ_pos k) (by rw [List.drop_drop]) (by omega) hdep
            (by simpa [Nat.add_assoc] using hcont)

private theorem cborDetMapD_runDet {maxDepth : Nat} {bs : List UInt8}
    {d : Nat} {xs : List UInt8} {cnt : Nat} {prev : Option (List UInt8)} {totLen : Nat}
    (h : CborDetMapD d xs cnt prev totLen) (hcnt : 0 < cnt) :
    ∀ {pos : Nat} {stk : List CborFrame} {fr : CborFrame},
      xs = bs.drop pos → pos ≤ bs.length → stk.length + d < maxDepth →
      ((prev = none ∧ fr = ⟨cborFrmMapKeyFirst, cnt, 0, 0, pos⟩) ∨
       (∃ ps pe, prev = some (sliceRange bs ps pe) ∧
          fr = ⟨cborFrmMapKeyNext, cnt, ps, pe, pos⟩)) →
      CborContRun maxDepth bs (pos + totLen) stk →
      cborRunDet maxDepth bs (bs.length - pos + 1) pos (fr :: stk) = true := by
  intro pos stk fr hxs hpos hdep hfr hcont
  match h with
  | .nil _ _ _ => omega
  | .cons _ _ cnt' prev lk lv lrest hk hlex hv hrest =>
      subst hxs; obtain ⟨hkpos, hkle⟩ := hk.toItem.bounds
      obtain ⟨hvpos, hvle⟩ := hv.toItem.bounds; simp only [List.length_drop] at hkle hvle
      refine cborDetItemD_runDet hk rfl hpos (by simp; omega) ?_
      have hpopK : cborPopFrames bs (pos + lk) (fr :: stk) =
          some (⟨cborFrmMapVal, cnt' + 1, pos, pos + lk, pos⟩ :: stk) := by
        rcases hfr with ⟨rfl, rfl⟩ | ⟨ps, pe, rfl, rfl⟩
        · simp [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapVal]
        · have hsl : sliceRange bs pos (pos + lk) = (bs.drop pos).take lk := by simp [sliceRange]
          simp [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext,
            cborFrmMapVal, hsl, hlex]
      unfold CborContRun; rw [hpopK]
      refine cborDetItemD_runDet hv (by rw [List.drop_drop]) (by omega) (by simp; omega) ?_
      cases cnt' with
      | zero =>
          cases hrest with
          | nil =>
              unfold CborContRun at hcont ⊢
              simpa [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext,
                cborFrmMapVal, Nat.add_assoc] using hcont
      | succ k =>
          unfold CborContRun
          rw [show cborPopFrames bs (pos + lk + lv)
              (⟨cborFrmMapVal, k + 1 + 1, pos, pos + lk, pos⟩ :: stk) =
              some (⟨cborFrmMapKeyNext, k + 1, pos, pos + lk, pos + lk + lv⟩ :: stk) by
            simp [cborPopFrames, cborFrmArr, cborFrmMapKeyFirst, cborFrmMapKeyNext, cborFrmMapVal]]
          have hsl : (bs.drop pos).take lk = sliceRange bs pos (pos + lk) := by simp [sliceRange]
          exact cborDetMapD_runDet hrest (Nat.succ_pos k) (by rw [List.drop_drop, Nat.add_assoc])
            (by omega) hdep (Or.inr ⟨pos, pos + lk, by rw [hsl], rfl⟩)
            (by simpa [Nat.add_assoc] using hcont)
end

/-- Exact equivalence between `cborValidDetDepth` and `CborDetItemD` (`≤ std3`). -/
theorem cborValidDetDepth_iff_CborDetItemD (maxDepth : Nat) (bs : List UInt8) :
    cborValidDetDepth maxDepth bs = true ↔ CborDetItemD maxDepth bs bs.length := by
  constructor
  · intro h
    obtain ⟨endPos, _, hit, ha⟩ := cborRunDet_sound (Nat.zero_le maxDepth)
      (Bool.and_eq_true_iff.mp h).2
    have hend : endPos = bs.length := ha; subst hend; simpa using hit
  · intro h
    obtain ⟨hpos, _⟩ := h.toItem.bounds
    have hne : (!bs.isEmpty) = true := by cases bs with | nil => simp at hpos | cons _ _ => rfl
    have hrun := cborDetItemD_runDet (maxDepth := maxDepth) (bs := bs) h
      (pos := 0) (stk := []) (by simp) (Nat.zero_le _) (by simp)
      (by simp [CborContRun, cborPopFrames])
    simp only [Nat.sub_zero] at hrun; simp [cborValidDetDepth, hne, hrun]

/-- Soundness of `cborValidDetDepth` against `CborDetItem` (`≤ std3`). -/
theorem cborValidDetDepth_sound {maxDepth : Nat} {bs : List UInt8}
    (h : cborValidDetDepth maxDepth bs = true) : CborDetItem bs bs.length :=
  ((cborValidDetDepth_iff_CborDetItemD maxDepth bs).mp h).toItem

/-- Completeness of `cborValidDetDepth` for any depth-bounded `CborDetItemD` (`≤ std3`). -/
theorem cborValidDetDepth_complete {maxDepth : Nat} {bs : List UInt8}
    (h : CborDetItemD maxDepth bs bs.length) : cborValidDetDepth maxDepth bs = true :=
  (cborValidDetDepth_iff_CborDetItemD maxDepth bs).mpr h

/-- Completeness of `cborValidDetDepth` when `bs.length - 1 ≤ maxDepth` (`≤ std3`). -/
theorem cborValidDetDepth_complete_of_item {maxDepth : Nat} {bs : List UInt8}
    (h : CborDetItem bs bs.length) (hd : bs.length - 1 ≤ maxDepth) :
    cborValidDetDepth maxDepth bs = true :=
  cborValidDetDepth_complete (h.toItemD.mono hd)

/-- Unconditional equivalence between `cborValidDet` and `CborDetItem` (`≤ std3`). -/
theorem cborValidDet_iff_CborDetItem (bs : List UInt8) :
    cborValidDet bs = true ↔ CborDetItem bs bs.length :=
  ⟨cborValidDetDepth_sound, fun h => cborValidDetDepth_complete_of_item h (Nat.sub_le _ _)⟩

#assert_std3 cborValidDetDepth_iff_CborDetItemD
#assert_std3 cborValidDetDepth_sound
#assert_std3 cborValidDetDepth_complete
#assert_std3 cborValidDetDepth_complete_of_item
#assert_std3 cborValidDet_iff_CborDetItem
end
