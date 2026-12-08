/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Wf
public import LeanQbe.T.Frontend.Bare.Utf8
public import LeanQbe.T.Frontend.Bare.Varint

/-!
# BARE (`draft-devault-bare-15`) Wire Denotation, Codec & Soundness (`Frontend.Bare.Denote`)

Pure `Init`-only wire semantics (`encode`, `decodeAt`, `decodeExact`), decidable typing
predicate `WellTyped`, and machine-checked round-trip + canonicality theorems (`<= std3`):
* Canonical `≤ 10`-byte ULEB128 (`uint`, tags, lengths) & ZigZag (`int`).
* Strict `bool`/`optional` discriminants (`0x00`/`0x01`, rejecting `≥ 0x02`).
* IEEE 754 bit-exact `f32`/`f64` (`UInt32`/`UInt64` carriers, preserving `-0.0` and all NaNs).
* Strict RFC 3629 UTF-8 strings (`str`), bounds-checked `data`/`data[N]`, `list<T>`/`list<T>[N]`.
* Wire-order-preserving `map<K><V>` rejecting duplicate keys, exact `enum` & `union` tags.
* Proves `decode_encode`, `decodeExact_encode`, `encode_of_decodeAt`, `decode_encode_inj`, and
  `decodeExact_encode_iff` (`<= std3`).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Frontend.Bare

/-- Semantic value universe for IETF `draft-devault-bare-15` schemas. -/
inductive BareVal : Type where
  | uint (v : UInt64)
  | int (v : Int64)
  | u8 (v : UInt8)
  | u16 (v : UInt16)
  | u32 (v : UInt32)
  | u64 (v : UInt64)
  | i8 (v : Int8)
  | i16 (v : Int16)
  | i32 (v : Int32)
  | i64 (v : Int64)
  | f32 (bits : UInt32)
  | f64 (bits : UInt64)
  | bool (v : Bool)
  | str (v : String)
  | data (v : ByteArray)
  | void
  | enum (tag : UInt64)
  | optional (v? : Option BareVal)
  | list (elems : List BareVal)
  | map (entries : List (BareVal × BareVal))
  | union (tag : UInt64) (payload : BareVal)
  | struct (fields : List BareVal)
  deriving Inhabited

/-- Embed a Lean `Float32` preserving exact IEEE 754 bit pattern. -/
def BareVal.ofFloat32 (x : Float32) : BareVal :=
  .f32 x.toBits

/-- Embed a Lean `Float` preserving exact IEEE 754 bit pattern. -/
def BareVal.ofFloat64 (x : Float) : BareVal :=
  .f64 x.toBits

/-- Structural Boolean equality on `BareVal` (including exact `ByteArray` octet comparison). -/
def beqBareVal : BareVal → BareVal → Bool
  | .uint a, .uint b => a == b
  | .int a, .int b => a == b
  | .u8 a, .u8 b => a == b
  | .u16 a, .u16 b => a == b
  | .u32 a, .u32 b => a == b
  | .u64 a, .u64 b => a == b
  | .i8 a, .i8 b => a == b
  | .i16 a, .i16 b => a == b
  | .i32 a, .i32 b => a == b
  | .i64 a, .i64 b => a == b
  | .f32 a, .f32 b => a == b
  | .f64 a, .f64 b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .data a, .data b => a.data.toList == b.data.toList
  | .void, .void => true
  | .enum a, .enum b => a == b
  | .optional a, .optional b => beqOpt a b
  | .list a, .list b => beqList a b
  | .map a, .map b => beqPairs a b
  | .union ta pa, .union tb pb => ta == tb && beqBareVal pa pb
  | .struct a, .struct b => beqList a b
  | _, _ => false
where
  beqOpt : Option BareVal → Option BareVal → Bool
    | none, none => true
    | some a, some b => beqBareVal a b
    | _, _ => false
  beqList : List BareVal → List BareVal → Bool
    | [], [] => true
    | a :: as, b :: bs => beqBareVal a b && beqList as bs
    | _, _ => false
  beqPairs : List (BareVal × BareVal) → List (BareVal × BareVal) → Bool
    | [], [] => true
    | (ka, va) :: as, (kb, vb) :: bs => beqBareVal ka kb && beqBareVal va vb && beqPairs as bs
    | _, _ => false

instance : BEq BareVal := ⟨beqBareVal⟩

/-- Typing predicate for BARE `map` key types (`KeyTy`). -/
def valKeyB : KeyTy → BareVal → Bool
  | .uint, .uint _ => true
  | .int, .int _ => true
  | .u8, .u8 _ => true
  | .u16, .u16 _ => true
  | .u32, .u32 _ => true
  | .u64, .u64 _ => true
  | .i8, .i8 _ => true
  | .i16, .i16 _ => true
  | .i32, .i32 _ => true
  | .i64, .i64 _ => true
  | .bool, .bool _ => true
  | .str, .str s => decide (s.toUTF8.size < u64Limit)
  | .enum vs, .enum tag => vs.any (fun p => p.2 == tag)
  | _, _ => false

/-- Check computable value well-typedness against a `ResolvedTy`. -/
def valWfB : ResolvedTy → BareVal → Bool
  | .uint, .uint _ => true
  | .int, .int _ => true
  | .u8, .u8 _ => true
  | .u16, .u16 _ => true
  | .u32, .u32 _ => true
  | .u64, .u64 _ => true
  | .i8, .i8 _ => true
  | .i16, .i16 _ => true
  | .i32, .i32 _ => true
  | .i64, .i64 _ => true
  | .f32, .f32 _ => true
  | .f64, .f64 _ => true
  | .bool, .bool _ => true
  | .str, .str s => decide (s.toUTF8.size < u64Limit)
  | .data none, .data bs => decide (bs.size < u64Limit)
  | .data (some n), .data bs => bs.size == n.toNat
  | .void, .void => true
  | .enum vs, .enum tag => vs.any (fun p => p.2 == tag)
  | .optional _, .optional none => true
  | .optional inner, .optional (some x) => valWfB inner x
  | .list elem none, .list xs => decide (xs.length < u64Limit) && valListB elem xs
  | .list elem (some n), .list xs => (xs.length == n.toNat) && valListB elem xs
  | .map key val, .map kvs =>
    decide (kvs.length < u64Limit) && hasNoDupsB (kvs.map Prod.fst) && valMapB key val kvs
  | .union arms, .union tag payload => valUnionB tag payload arms
  | .struct fields, .struct vs => valStructB fields vs
  | _, _ => false
where
  valListB (elem : ResolvedTy) : List BareVal → Bool
    | [] => true
    | x :: xs => valWfB elem x && valListB elem xs
  valMapB (key : KeyTy) (val : ResolvedTy) : List (BareVal × BareVal) → Bool
    | [] => true
    | (k, v) :: rest => valKeyB key k && valWfB val v && valMapB key val rest
  valUnionB (tag : UInt64) (payload : BareVal) : List (UInt64 × ResolvedTy) → Bool
    | [] => false
    | (t, ty) :: rest => if t == tag then valWfB ty payload else valUnionB tag payload rest
  valStructB : List (String × ResolvedTy) → List BareVal → Bool
    | [], [] => true
    | (_, ft) :: fs, v :: vs => valWfB ft v && valStructB fs vs
    | _, _ => false

/-- Prop-level typing relation (`WellTyped t v ↔ valWfB t v = true`). -/
def WellTyped (t : ResolvedTy) (v : BareVal) : Prop :=
  valWfB t v = true

/-- Canonical wire encoder for BARE `map` key values. -/
def encodeKey : KeyTy → BareVal → ByteArray
  | .uint, .uint v => encodeUint v
  | .int, .int v => encodeInt v
  | .u8, .u8 v => encodeU8 v
  | .u16, .u16 v => encodeU16 v
  | .u32, .u32 v => encodeU32 v
  | .u64, .u64 v => encodeU64 v
  | .i8, .i8 v => encodeI8 v
  | .i16, .i16 v => encodeI16 v
  | .i32, .i32 v => encodeI32 v
  | .i64, .i64 v => encodeI64 v
  | .bool, .bool false => [0].toByteArray
  | .bool, .bool true => [1].toByteArray
  | .str, .str s => encodeUint (UInt64.ofNat s.toUTF8.size) ++ s.toUTF8
  | .enum _, .enum tag => encodeUint tag
  | _, _ => ByteArray.empty

/-- Canonical wire encoder for BARE values (`draft-devault-bare-15` §3). -/
def encode : ResolvedTy → BareVal → ByteArray
  | .uint, .uint v => encodeUint v
  | .int, .int v => encodeInt v
  | .u8, .u8 v => encodeU8 v
  | .u16, .u16 v => encodeU16 v
  | .u32, .u32 v => encodeU32 v
  | .u64, .u64 v => encodeU64 v
  | .i8, .i8 v => encodeI8 v
  | .i16, .i16 v => encodeI16 v
  | .i32, .i32 v => encodeI32 v
  | .i64, .i64 v => encodeI64 v
  | .f32, .f32 bits => encodeU32 bits
  | .f64, .f64 bits => encodeU64 bits
  | .bool, .bool false => [0].toByteArray
  | .bool, .bool true => [1].toByteArray
  | .str, .str s => encodeUint (UInt64.ofNat s.toUTF8.size) ++ s.toUTF8
  | .data none, .data bs => encodeUint (UInt64.ofNat bs.size) ++ bs
  | .data (some _), .data bs => bs
  | .void, .void => ByteArray.empty
  | .enum _, .enum tag => encodeUint tag
  | .optional _, .optional none => [0].toByteArray
  | .optional inner, .optional (some x) => [1].toByteArray ++ encode inner x
  | .list elem none, .list xs => encodeUint (UInt64.ofNat xs.length) ++ encodeList elem xs
  | .list elem (some _), .list xs => encodeList elem xs
  | .map key val, .map kvs => encodeUint (UInt64.ofNat kvs.length) ++ encodeMap key val kvs
  | .union arms, .union tag payload => encodeUint tag ++ encodeUnion tag payload arms
  | .struct fields, .struct vs => encodeStruct fields vs
  | _, _ => ByteArray.empty
where
  encodeList (elem : ResolvedTy) : List BareVal → ByteArray
    | [] => ByteArray.empty
    | x :: xs => encode elem x ++ encodeList elem xs
  encodeMap (key : KeyTy) (val : ResolvedTy) : List (BareVal × BareVal) → ByteArray
    | [] => ByteArray.empty
    | (k, v) :: rest => encodeKey key k ++ encode val v ++ encodeMap key val rest
  encodeUnion (tag : UInt64) (payload : BareVal) : List (UInt64 × ResolvedTy) → ByteArray
    | [] => ByteArray.empty
    | (t, ty) :: rest => if t == tag then encode ty payload else encodeUnion tag payload rest
  encodeStruct : List (String × ResolvedTy) → List BareVal → ByteArray
    | (_, ft) :: fs, v :: vs => encode ft v ++ encodeStruct fs vs
    | _, _ => ByteArray.empty

/-- Canonical wire decoder for BARE `map` key types starting at `pos`. -/
def decodeKeyAt : KeyTy → ByteArray → Nat → Option (BareVal × Nat)
  | .uint, bs, pos => decodeUintAt bs pos |>.map fun (v, p) => (.uint v, p)
  | .int, bs, pos => decodeIntAt bs pos |>.map fun (v, p) => (.int v, p)
  | .u8, bs, pos => decodeU8At bs pos |>.map fun (v, p) => (.u8 v, p)
  | .u16, bs, pos => decodeU16At bs pos |>.map fun (v, p) => (.u16 v, p)
  | .u32, bs, pos => decodeU32At bs pos |>.map fun (v, p) => (.u32 v, p)
  | .u64, bs, pos => decodeU64At bs pos |>.map fun (v, p) => (.u64 v, p)
  | .i8, bs, pos => decodeI8At bs pos |>.map fun (v, p) => (.i8 v, p)
  | .i16, bs, pos => decodeI16At bs pos |>.map fun (v, p) => (.i16 v, p)
  | .i32, bs, pos => decodeI32At bs pos |>.map fun (v, p) => (.i32 v, p)
  | .i64, bs, pos => decodeI64At bs pos |>.map fun (v, p) => (.i64 v, p)
  | .bool, bs, pos =>
    if h : pos < bs.size then
      if bs[pos] == 0 then some (.bool false, pos + 1)
      else if bs[pos] == 1 then some (.bool true, pos + 1)
      else none
    else none
  | .str, bs, pos =>
    match decodeUintAt bs pos with
    | some (len, dataPos) =>
      if dataPos + len.toNat ≤ bs.size then
        match String.fromUTF8? (bs.extract dataPos (dataPos + len.toNat)) with
        | some s => some (.str s, dataPos + len.toNat)
        | none => none
      else none
    | none => none
  | .enum vs, bs, pos =>
    match decodeUintAt bs pos with
    | some (tag, endPos) =>
      if vs.any (fun p => p.2 == tag) then some (.enum tag, endPos) else none
    | none => none

mutual
  /-- Strict `draft-devault-bare-15` wire decoder for `t : ResolvedTy` starting at `pos`. -/
  def decodeAt (t : ResolvedTy) (bs : ByteArray) (pos : Nat) : Option (BareVal × Nat) :=
    match t with
    | .uint => decodeKeyAt .uint bs pos
    | .int => decodeKeyAt .int bs pos
    | .u8 => decodeKeyAt .u8 bs pos
    | .u16 => decodeKeyAt .u16 bs pos
    | .u32 => decodeKeyAt .u32 bs pos
    | .u64 => decodeKeyAt .u64 bs pos
    | .i8 => decodeKeyAt .i8 bs pos
    | .i16 => decodeKeyAt .i16 bs pos
    | .i32 => decodeKeyAt .i32 bs pos
    | .i64 => decodeKeyAt .i64 bs pos
    | .f32 => decodeU32At bs pos |>.map fun (b, p) => (.f32 b, p)
    | .f64 => decodeU64At bs pos |>.map fun (b, p) => (.f64 b, p)
    | .bool => decodeKeyAt .bool bs pos
    | .str => decodeKeyAt .str bs pos
    | .data none =>
      match decodeUintAt bs pos with
      | some (len, dataPos) =>
        if dataPos + len.toNat ≤ bs.size then
          some (.data (bs.extract dataPos (dataPos + len.toNat)), dataPos + len.toNat)
        else none
      | none => none
    | .data (some n) =>
      if pos + n.toNat ≤ bs.size then
        some (.data (bs.extract pos (pos + n.toNat)), pos + n.toNat)
      else none
    | .void =>
      if pos ≤ bs.size then some (.void, pos) else none
    | .enum vs => decodeKeyAt (.enum vs) bs pos
    | .optional inner =>
      if h : pos < bs.size then
        if bs[pos] == 0 then some (.optional none, pos + 1)
        else if bs[pos] == 1 then
          match decodeAt inner bs (pos + 1) with
          | some (v, endPos) => some (.optional (some v), endPos)
          | none => none
        else none
      else none
    | .list elem none =>
      match decodeUintAt bs pos with
      | some (count, itemsPos) =>
        if count.toNat ≤ bs.size - itemsPos then
          match decodeListAt elem count.toNat bs itemsPos with
          | some (xs, endPos) => some (.list xs, endPos)
          | none => none
        else none
      | none => none
    | .list elem (some n) =>
      if n.toNat ≤ bs.size - pos then
        match decodeListAt elem n.toNat bs pos with
        | some (xs, endPos) => some (.list xs, endPos)
        | none => none
      else none
    | .map key val =>
      match decodeUintAt bs pos with
      | some (count, itemsPos) =>
        if count.toNat ≤ bs.size - itemsPos then
          match decodeMapAt key val count.toNat bs itemsPos with
          | some (kvs, endPos) =>
            if hasNoDupsB (kvs.map Prod.fst) then some (.map kvs, endPos) else none
          | none => none
        else none
      | none => none
    | .union arms =>
      match decodeUintAt bs pos with
      | some (tag, armPos) => decodeUnionArms tag arms bs armPos
      | none => none
    | .struct fields =>
      match decodeStructFields fields bs pos with
      | some (vs, endPos) => some (.struct vs, endPos)
      | none => none
  termination_by (sizeOf t, 0)

  /-- Decode exactly `n` elements of `elem` starting at `pos`. -/
  def decodeListAt (elem : ResolvedTy) (n : Nat) (bs : ByteArray) (pos : Nat) :
      Option (List BareVal × Nat) :=
    match n with
    | 0 => if pos ≤ bs.size then some ([], pos) else none
    | k + 1 =>
      match decodeAt elem bs pos with
      | some (x, mid) =>
        match decodeListAt elem k bs mid with
        | some (xs, endPos) => some (x :: xs, endPos)
        | none => none
      | none => none
  termination_by (sizeOf elem, n + 1)

  /-- Decode exactly `n` entries `(key, val)` starting at `pos`. -/
  def decodeMapAt (key : KeyTy) (val : ResolvedTy) (n : Nat) (bs : ByteArray) (pos : Nat) :
      Option (List (BareVal × BareVal) × Nat) :=
    match n with
    | 0 => if pos ≤ bs.size then some ([], pos) else none
    | k + 1 =>
      match decodeKeyAt key bs pos with
      | some (kv, mid1) =>
        match decodeAt val bs mid1 with
        | some (vv, mid2) =>
          match decodeMapAt key val k bs mid2 with
          | some (rest, endPos) => some ((kv, vv) :: rest, endPos)
          | none => none
        | none => none
      | none => none
  termination_by (sizeOf val, n + 1)

  /-- Dispatch parsed union `tag` across `arms` and decode its payload at `pos`. -/
  def decodeUnionArms (tag : UInt64) (arms : List (UInt64 × ResolvedTy))
      (bs : ByteArray) (pos : Nat) : Option (BareVal × Nat) :=
    match arms with
    | [] => none
    | (t, ty) :: rest =>
      if t == tag then
        match decodeAt ty bs pos with
        | some (payload, endPos) => some (.union tag payload, endPos)
        | none => none
      else
        decodeUnionArms tag rest bs pos
  termination_by (sizeOf arms, 0)

  /-- Decode all fields of a BARE `struct` sequentially starting at `pos`. -/
  def decodeStructFields (fields : List (String × ResolvedTy))
      (bs : ByteArray) (pos : Nat) : Option (List BareVal × Nat) :=
    match fields with
    | [] => if pos ≤ bs.size then some ([], pos) else none
    | (_, ft) :: rest =>
      match decodeAt ft bs pos with
      | some (v, mid) =>
        match decodeStructFields rest bs mid with
        | some (vs, endPos) => some (v :: vs, endPos)
        | none => none
      | none => none
  termination_by (sizeOf fields, 0)
end

/-- Whole-buffer BARE decoder: decodes starting at offset `0` and rejects trailing octets. -/
def decodeExact (t : ResolvedTy) (bs : ByteArray) : Option BareVal :=
  match decodeAt t bs 0 with
  | some (v, endPos) => if endPos == bs.size then some v else none
  | none => none

end LeanQbe.T.Frontend.Bare

end

public section

namespace LeanQbe.T.Frontend.Bare

/-! ### `BEq`, `LawfulBEq`, and `DecidableEq BareVal` -/

private theorem byteArray_beq_iff (a b : ByteArray) :
    (a.data.toList == b.data.toList) = true ↔ a = b := by
  rw [beq_iff_eq]; exact ⟨fun h => ByteArray.ext (Array.ext' h), fun h => h ▸ rfl⟩

mutual
  theorem bareVal_eq_of_beq (a b : BareVal) (h : beqBareVal a b = true) : a = b := by
    unfold beqBareVal at h; split at h <;> first
      | (simp only [beq_iff_eq] at h; rw [h])
      | (rw [(byteArray_beq_iff _ _).mp h])
      | exact congrArg BareVal.optional (opt_eq_of_beq _ _ h)
      | exact congrArg BareVal.list (list_eq_of_beq _ _ h)
      | exact congrArg BareVal.map (pairs_eq_of_beq _ _ h)
      | exact congrArg BareVal.struct (list_eq_of_beq _ _ h)
      | (simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, bareVal_eq_of_beq _ _ h.2])
      | rfl
      | cases h
  termination_by sizeOf a

  private theorem opt_eq_of_beq (oa ob : Option BareVal) (h : beqBareVal.beqOpt oa ob = true) :
      oa = ob := by
    unfold beqBareVal.beqOpt at h; split at h
    · rfl
    · exact congrArg some (bareVal_eq_of_beq _ _ h)
    · cases h
  termination_by sizeOf oa

  private theorem list_eq_of_beq (xs ys : List BareVal) (h : beqBareVal.beqList xs ys = true) :
      xs = ys := by
    unfold beqBareVal.beqList at h; split at h
    · rfl
    · simp only [Bool.and_eq_true] at h; rw [bareVal_eq_of_beq _ _ h.1, list_eq_of_beq _ _ h.2]
    · cases h
  termination_by sizeOf xs

  private theorem pairs_eq_of_beq (xs ys : List (BareVal × BareVal))
      (h : beqBareVal.beqPairs xs ys = true) : xs = ys := by
    unfold beqBareVal.beqPairs at h; split at h
    · rfl
    · simp only [Bool.and_eq_true] at h
      rw [bareVal_eq_of_beq _ _ h.1.1, bareVal_eq_of_beq _ _ h.1.2, pairs_eq_of_beq _ _ h.2]
    · cases h
  termination_by sizeOf xs
end

mutual
  theorem beq_of_bareVal_eq (a : BareVal) : beqBareVal a a = true := by match a with
    | .uint _ | .int _ | .u8 _ | .u16 _ | .u32 _ | .u64 _
    | .i8 _ | .i16 _ | .i32 _ | .i64 _ | .f32 _ | .f64 _
    | .bool _ | .str _ | .void | .enum _ => simp [beqBareVal]
    | .data d => simp only [beqBareVal]; exact (byteArray_beq_iff d d).mpr rfl
    | .optional none => simp [beqBareVal, beqBareVal.beqOpt]
    | .optional (some x) => simp only [beqBareVal, beqBareVal.beqOpt]; exact beq_of_bareVal_eq x
    | .list xs => simp only [beqBareVal]; exact list_beq_refl xs
    | .map kvs => simp only [beqBareVal]; exact pairs_beq_refl kvs
    | .union _ p =>
      simp only [beqBareVal, beq_self_eq_true, Bool.true_and]; exact beq_of_bareVal_eq p
    | .struct xs => simp only [beqBareVal]; exact list_beq_refl xs
  termination_by sizeOf a

  private theorem list_beq_refl (xs : List BareVal) :
      beqBareVal.beqList xs xs = true := by match xs with
    | [] => simp [beqBareVal.beqList]
    | x :: tl =>
      simp only [beqBareVal.beqList, Bool.and_eq_true]
      exact ⟨beq_of_bareVal_eq x, list_beq_refl tl⟩
  termination_by sizeOf xs

  private theorem pairs_beq_refl (kvs : List (BareVal × BareVal)) :
      beqBareVal.beqPairs kvs kvs = true := by match kvs with
    | [] => simp [beqBareVal.beqPairs]
    | (k, v) :: tl =>
      simp only [beqBareVal.beqPairs, Bool.and_eq_true]
      exact ⟨⟨beq_of_bareVal_eq k, beq_of_bareVal_eq v⟩, pairs_beq_refl tl⟩
  termination_by sizeOf kvs
end

instance : LawfulBEq BareVal where
  eq_of_beq h := bareVal_eq_of_beq _ _ h
  rfl := beq_of_bareVal_eq _

/-- Constructive `DecidableEq BareVal` backed by `beqBareVal`. -/
instance : DecidableEq BareVal := fun a b =>
  if h : beqBareVal a b = true then
    isTrue (bareVal_eq_of_beq a b h)
  else
    isFalse fun heq => h (heq ▸ beq_of_bareVal_eq a)

/-! ### Key Round-Trip & Canonicality -/

private theorem wrap_canon {α : Type} {dec : ByteArray → Nat → Option (α × Nat)}
    {wrap : α → BareVal} {enc : α → ByteArray} {bs : ByteArray} {pos endPos : Nat} {v : BareVal}
    (hcanon : ∀ {x e}, dec bs pos = some (x, e) →
      pos < e ∧ e ≤ bs.size ∧ bs.extract pos e = enc x)
    (h : (Option.map (fun p => (wrap p.1, p.2)) (dec bs pos)) = some (v, endPos)) :
    ∃ x : α, v = wrap x ∧ pos < endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = enc x := by
  cases hd : dec bs pos with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨x, e⟩
    simp only [hd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨x, rfl, hcanon hd⟩

private theorem wrap_canon_fixed {α : Type} {dec : ByteArray → Nat → Option (α × Nat)}
    {wrap : α → BareVal} {enc : α → ByteArray} {w : Nat} {bs : ByteArray} {pos endPos : Nat}
    {v : BareVal} (hw : 0 < w)
    (hcanon : ∀ {x e}, dec bs pos = some (x, e) →
      e = pos + w ∧ e ≤ bs.size ∧ bs.extract pos e = enc x)
    (h : (Option.map (fun p => (wrap p.1, p.2)) (dec bs pos)) = some (v, endPos)) :
    ∃ x : α, v = wrap x ∧ pos < endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = enc x :=
  wrap_canon (fun hd => by rcases hcanon hd with ⟨rfl, h2, hex⟩; exact ⟨by omega, h2, hex⟩) h

private theorem ba_split2 (bs0 x y bs1 : ByteArray) :
    bs0 ++ (x ++ y) ++ bs1 = bs0 ++ x ++ (y ++ bs1) := by simp only [ByteArray.append_assoc]

private theorem ba_split2' (bs0 x y bs1 : ByteArray) :
    bs0 ++ x ++ (y ++ bs1) = (bs0 ++ x) ++ y ++ bs1 := by simp only [ByteArray.append_assoc]

private theorem ba_extract2 (bs0 e x bs1 : ByteArray) :
    (bs0 ++ e ++ (x ++ bs1)).extract (bs0.size + e.size) (bs0.size + e.size + x.size) = x := by
  have h0 := byteArray_extract_slice (bs0 ++ e) x bs1
  simpa only [ByteArray.append_assoc, ByteArray.size_append, Nat.add_assoc] using h0

private theorem ba_getElem_byte (b : UInt8) (bs0 bs1 : ByteArray)
    (hlt : bs0.size < (bs0 ++ [b].toByteArray ++ bs1).size) :
    (bs0 ++ [b].toByteArray ++ bs1)[bs0.size]'hlt = b := by
  simpa using byteArray_getElem_append_mid bs0 [b].toByteArray bs1 0 (by simp)

/-- Well-typed key encoding is strictly nonempty (`≥ 1` octet). -/
theorem encodeKey_size_pos {k : KeyTy} {v : BareVal} (h : valKeyB k v = true) :
    1 ≤ (encodeKey k v).size := by
  cases k <;> cases v <;> simp only [valKeyB] at h <;> try cases h
  case uint.uint v => exact (encodeUint_size_bounds v).1
  case int.int v => exact (encodeUint_size_bounds (zigzagEncode v)).1
  case bool.bool b => cases b <;> decide
  case str.str s =>
    have hb := (encodeUint_size_bounds (UInt64.ofNat s.toUTF8.size)).1
    simp only [encodeKey, ByteArray.size_append]; omega
  case enum.enum vs tag => exact (encodeUint_size_bounds tag).1
  all_goals simp [encodeKey, encodeU8, encodeU16, encodeU32, encodeU64,
    encodeI8, encodeI16, encodeI32, encodeI64, encodeFixedLE_size]

/-- Round-trip of key decoding right after arbitrary prefix `bs0` and suffix `bs1`. -/
theorem decodeKeyAt_encodeKey_append {k : KeyTy} {v : BareVal} (hv : valKeyB k v = true)
    (bs0 bs1 : ByteArray) :
    decodeKeyAt k (bs0 ++ encodeKey k v ++ bs1) bs0.size =
      some (v, bs0.size + (encodeKey k v).size) := by
  cases k <;> cases v <;> simp only [valKeyB] at hv <;> try cases hv
  case uint.uint v => simp [decodeKeyAt, encodeKey, decodeUintAt_encodeUint_append]
  case int.int v => simp [decodeKeyAt, encodeKey, decodeIntAt_encodeInt_append]
  case u8.u8 v =>
    simpa [decodeKeyAt, encodeKey, encodeU8, encodeFixedLE_size] using
      decodeU8At_encodeU8_append v bs0 bs1
  case u16.u16 v =>
    simpa [decodeKeyAt, encodeKey, encodeU16, encodeFixedLE_size] using
      decodeU16At_encodeU16_append v bs0 bs1
  case u32.u32 v =>
    simpa [decodeKeyAt, encodeKey, encodeU32, encodeFixedLE_size] using
      decodeU32At_encodeU32_append v bs0 bs1
  case u64.u64 v =>
    simpa [decodeKeyAt, encodeKey, encodeU64, encodeFixedLE_size] using
      decodeU64At_encodeU64_append v bs0 bs1
  case i8.i8 v =>
    simpa [decodeKeyAt, encodeKey, encodeI8, encodeU8, encodeFixedLE_size] using
      decodeI8At_encodeI8_append v bs0 bs1
  case i16.i16 v =>
    simpa [decodeKeyAt, encodeKey, encodeI16, encodeU16, encodeFixedLE_size] using
      decodeI16At_encodeI16_append v bs0 bs1
  case i32.i32 v =>
    simpa [decodeKeyAt, encodeKey, encodeI32, encodeU32, encodeFixedLE_size] using
      decodeI32At_encodeI32_append v bs0 bs1
  case i64.i64 v =>
    simpa [decodeKeyAt, encodeKey, encodeI64, encodeU64, encodeFixedLE_size] using
      decodeI64At_encodeI64_append v bs0 bs1
  case bool.bool b =>
    cases b
    · have hlt : bs0.size < (bs0 ++ [0].toByteArray ++ bs1).size := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
      have hget := ba_getElem_byte 0 bs0 bs1 hlt
      unfold decodeKeyAt encodeKey; dsimp only
      simp only [hlt, ↓reduceDIte, hget, beq_self_eq_true, ↓reduceIte,
        List.size_toByteArray, List.length_singleton]
    · have hlt : bs0.size < (bs0 ++ [1].toByteArray ++ bs1).size := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
      have hget := ba_getElem_byte 1 bs0 bs1 hlt
      unfold decodeKeyAt encodeKey; dsimp only
      simp only [hlt, ↓reduceDIte, hget, beq_false_of_ne (by decide : (1 : UInt8) ≠ 0),
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        List.size_toByteArray, List.length_singleton]
  case str.str s =>
    have hs_lt : s.toUTF8.size < 2 ^ 64 := by simpa [u64Limit] using hv
    have hlen_nat : (UInt64.ofNat s.toUTF8.size).toNat = s.toUTF8.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs_lt]
    have hu := decodeUintAt_encodeUint_append (UInt64.ofNat s.toUTF8.size) bs0 (s.toUTF8 ++ bs1)
    have hextr := ba_extract2 bs0 (encodeUint (UInt64.ofNat s.toUTF8.size)) s.toUTF8 bs1
    have hbd : bs0.size + (encodeUint (UInt64.ofNat s.toUTF8.size)).size + s.toUTF8.size ≤
        (bs0 ++ encodeUint (UInt64.ofNat s.toUTF8.size) ++ (s.toUTF8 ++ bs1)).size := by
      simp only [ByteArray.size_append]; omega
    unfold decodeKeyAt encodeKey; dsimp only
    rw [ba_split2, hu]; dsimp only; rw [hlen_nat]
    simp only [hbd, ↓reduceIte, hextr, fromUTF8?_toUTF8]
    simp only [ByteArray.size_append, Nat.add_assoc]
  case enum.enum vs tag =>
    unfold decodeKeyAt encodeKey; dsimp only
    rw [decodeUintAt_encodeUint_append tag bs0 bs1]; simp [hv]

/-- Canonicality of `decodeKeyAt`: guarantees well-typedness, bounds, and exact slice. -/
theorem encodeKey_of_decodeKeyAt {k : KeyTy} {bs : ByteArray} {pos endPos : Nat} {v : BareVal}
    (h : decodeKeyAt k bs pos = some (v, endPos)) :
    valKeyB k v = true ∧ pos < endPos ∧ endPos ≤ bs.size ∧
      bs.extract pos endPos = encodeKey k v := by
  cases k <;> unfold decodeKeyAt at h
  case uint =>
    rcases wrap_canon encodeUint_of_decodeUintAt h with ⟨x, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case int =>
    rcases wrap_canon encodeInt_of_decodeIntAt h with ⟨x, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case u8 =>
    rcases wrap_canon_fixed (by decide) encodeU8_of_decodeU8At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case u16 =>
    rcases wrap_canon_fixed (by decide) encodeU16_of_decodeU16At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case u32 =>
    rcases wrap_canon_fixed (by decide) encodeU32_of_decodeU32At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case u64 =>
    rcases wrap_canon_fixed (by decide) encodeU64_of_decodeU64At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case i8 =>
    rcases wrap_canon_fixed (by decide) encodeI8_of_decodeI8At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case i16 =>
    rcases wrap_canon_fixed (by decide) encodeI16_of_decodeI16At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case i32 =>
    rcases wrap_canon_fixed (by decide) encodeI32_of_decodeI32At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case i64 =>
    rcases wrap_canon_fixed (by decide) encodeI64_of_decodeI64At h with ⟨_, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case bool =>
    by_cases hpos : pos < bs.size
    · simp only [hpos, ↓reduceDIte] at h; by_cases h0 : bs[pos] = 0
      · have hb0 : (bs[pos] == 0) = true := beq_iff_eq.mpr h0
        simp only [hb0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, Nat.lt_succ_self pos, hpos, ?_⟩
        rw [ByteArray.extract_add_one hpos, h0]; rfl
      · have hb0 : (bs[pos] == 0) = false := beq_false_of_ne h0
        simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h; by_cases h1 : bs[pos] = 1
        · have hb1 : (bs[pos] == 1) = true := beq_iff_eq.mpr h1
          simp only [hb1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨rfl, Nat.lt_succ_self pos, hpos, ?_⟩
          rw [ByteArray.extract_add_one hpos, h1]; rfl
        · simp [beq_false_of_ne h1] at h
    · simp [hpos] at h
  case str =>
    cases hd : decodeUintAt bs pos with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨len, dataPos⟩
      simp only [hd] at h; by_cases hbd : dataPos + len.toNat ≤ bs.size
      · simp only [hbd, ↓reduceIte] at h
        cases hutf : String.fromUTF8? (bs.extract dataPos (dataPos + len.toNat)) with
        | none => simp [hutf] at h
        | some s =>
          simp only [hutf, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases encodeUint_of_decodeUintAt hd with ⟨hlt, hle, hexLen⟩
          have hutfEq := toUTF8_of_fromUTF8? hutf
          have hsz : s.toUTF8.size = len.toNat := by rw [hutfEq, ByteArray.size_extract]; omega
          have hs_lt : s.toUTF8.size < u64Limit := hsz ▸ len.toNat_lt
          have hlen_eq : UInt64.ofNat s.toUTF8.size = len := hsz ▸ UInt64.ofNat_toNat
          refine ⟨by simpa [valKeyB] using hs_lt, by omega, hbd, ?_⟩
          rw [ByteArray.extract_eq_extract_append_extract dataPos (by omega) (by omega),
            hexLen, ← hutfEq, ← hlen_eq]; rfl
      · simp [hbd] at h
  case enum vs =>
    cases hd : decodeUintAt bs pos with
    | none => simp [hd] at h
    | some p =>
      rcases p with ⟨tag, e⟩
      simp only [hd] at h; by_cases hany : vs.any (fun q => q.2 == tag) = true
      · simp only [hany, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rcases encodeUint_of_decodeUintAt hd with ⟨hlt, hle, hex⟩
        exact ⟨hany, hlt, hle, hex⟩
      · have hany' : vs.any (fun q => q.2 == tag) = false := by
          cases hb : vs.any (fun q => q.2 == tag) <;> simp_all
        simp [hany'] at h

private theorem encode_asKeyTy {k : KeyTy} {v : BareVal} :
    encode k.toResolvedTy v = encodeKey k v := by
  cases k <;> cases v <;> try simp [KeyTy.toResolvedTy, encode, encodeKey]
  rename_i b; cases b <;> simp [encode]

private theorem valWfB_asKeyTy {k : KeyTy} {v : BareVal} :
    valWfB k.toResolvedTy v = valKeyB k v := by
  cases k <;> cases v <;> simp [KeyTy.toResolvedTy, valWfB, valKeyB]

private theorem decodeAt_key_eq (k : KeyTy) (bs : ByteArray) (pos : Nat) :
    decodeAt k.toResolvedTy bs pos = decodeKeyAt k bs pos := by
  cases k <;> simp only [KeyTy.toResolvedTy] <;> rw [decodeAt]

private theorem decodeKey_resolved_rt {k : KeyTy} {v : BareVal}
    (hwt : WellTyped k.toResolvedTy v) (bs0 bs1 : ByteArray) :
    decodeAt k.toResolvedTy (bs0 ++ encode k.toResolvedTy v ++ bs1) bs0.size =
      some (v, bs0.size + (encode k.toResolvedTy v).size) := by
  rw [decodeAt_key_eq, encode_asKeyTy]
  exact decodeKeyAt_encodeKey_append (by rw [← valWfB_asKeyTy]; exact hwt) bs0 bs1

private theorem decodeKey_resolved_canon {k : KeyTy} {bs : ByteArray} {pos endPos : Nat}
    {v : BareVal} (h : decodeAt k.toResolvedTy bs pos = some (v, endPos)) :
    WellTyped k.toResolvedTy v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
      bs.extract pos endPos = encode k.toResolvedTy v := by
  rw [decodeAt_key_eq] at h
  rcases encodeKey_of_decodeKeyAt h with ⟨hk, hlt, hle, hex⟩
  exact ⟨by rw [WellTyped, valWfB_asKeyTy]; exact hk, Nat.le_of_lt hlt, hle,
    hex.trans encode_asKeyTy.symm⟩

private theorem minWireBytes_key {k : KeyTy} {v : BareVal} (hwt : WellTyped k.toResolvedTy v) :
    k.toResolvedTy.minWireBytes ≤ (encode k.toResolvedTy v).size := by
  have hk : valKeyB k v = true := by rw [← valWfB_asKeyTy]; exact hwt
  rw [encode_asKeyTy]
  cases k <;> cases v <;> simp only [valKeyB] at hk <;> try exact absurd hk Bool.false_ne_true
  case uint.uint v => exact (encodeUint_size_bounds v).1
  case int.int v => exact (encodeUint_size_bounds (zigzagEncode v)).1
  case bool.bool b => cases b <;> simp [KeyTy.toResolvedTy, ResolvedTy.minWireBytes, encodeKey]
  case str.str s =>
    have hb := (encodeUint_size_bounds (UInt64.ofNat s.toUTF8.size)).1
    simp only [KeyTy.toResolvedTy, ResolvedTy.minWireBytes, encodeKey, ByteArray.size_append]; omega
  case enum.enum vs tag => exact (encodeUint_size_bounds tag).1
  all_goals simp [KeyTy.toResolvedTy, ResolvedTy.minWireBytes, encodeKey,
    encodeU8, encodeU16, encodeU32, encodeU64, encodeI8, encodeI16, encodeI32, encodeI64,
    encodeFixedLE_size]

/-! ### Full `ResolvedTy` Lower Bounds, Round-Trip & Canonicality -/

mutual
  /-- Every well-formed, well-typed value meets its static minimum wire byte bound (`<= std3`). -/
  theorem minWireBytes_le_encode (t : ResolvedTy) (v : BareVal)
      (hwf : t.Wf) (hwt : WellTyped t v) : t.minWireBytes ≤ (encode t v).size := by
    match t with
    | .uint => exact minWireBytes_key (k := .uint) hwt
    | .int => exact minWireBytes_key (k := .int) hwt
    | .u8 => exact minWireBytes_key (k := .u8) hwt
    | .u16 => exact minWireBytes_key (k := .u16) hwt
    | .u32 => exact minWireBytes_key (k := .u32) hwt
    | .u64 => exact minWireBytes_key (k := .u64) hwt
    | .i8 => exact minWireBytes_key (k := .i8) hwt
    | .i16 => exact minWireBytes_key (k := .i16) hwt
    | .i32 => exact minWireBytes_key (k := .i32) hwt
    | .i64 => exact minWireBytes_key (k := .i64) hwt
    | .f32 =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      simp [ResolvedTy.minWireBytes, encode, encodeU32, encodeFixedLE_size]
    | .f64 =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      simp [ResolvedTy.minWireBytes, encode, encodeU64, encodeFixedLE_size]
    | .bool => exact minWireBytes_key (k := .bool) hwt
    | .str => exact minWireBytes_key (k := .str) hwt
    | .data none =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i bs
      have hb := (encodeUint_size_bounds (UInt64.ofNat bs.size)).1
      simp only [ResolvedTy.minWireBytes, encode, ByteArray.size_append]; omega
    | .data (some n) =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      simp only [beq_iff_eq] at hwt
      simp [ResolvedTy.minWireBytes, encode, hwt]
    | .void =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      decide
    | .enum vs => exact minWireBytes_key (k := .enum vs) hwt
    | .optional _ =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i o
      cases o
      · rw [ResolvedTy.minWireBytes, encode]; decide
      · simp only [ResolvedTy.minWireBytes, encode, ByteArray.size_append, List.size_toByteArray,
          List.length_singleton]
        exact Nat.le_add_right 1 _
    | .list _ none =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i xs
      have hb := (encodeUint_size_bounds (UInt64.ofNat xs.length)).1
      simp only [ResolvedTy.minWireBytes, encode, ByteArray.size_append]; omega
    | .list elem (some n) =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i xs
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [Bool.and_eq_true, beq_iff_eq] at hwt
      have hle := encodeList_size_ge elem xs hwf.1.2 hwt.2
      simp only [ResolvedTy.minWireBytes, encode, ← hwt.1]
      exact hle
    | .map _ _ =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i kvs
      have hb := (encodeUint_size_bounds (UInt64.ofNat kvs.length)).1
      simp only [ResolvedTy.minWireBytes, encode, ByteArray.size_append]; omega
    | .union _ =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i tag _
      have hb := (encodeUint_size_bounds tag).1
      simp only [ResolvedTy.minWireBytes, encode, ByteArray.size_append]; omega
    | .struct fields =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfStructFieldsB,
        Bool.and_eq_true] at hwf
      simpa [ResolvedTy.minWireBytes, encode] using encodeStruct_size_ge fields _ hwf.2 hwt
  termination_by (sizeOf t, 0)

  private theorem encodeList_size_ge (elem : ResolvedTy) (xs : List BareVal)
      (hwf : elem.Wf) (hl : valWfB.valListB elem xs = true) :
      xs.length * elem.minWireBytes ≤ (encode.encodeList elem xs).size := by
    match xs with
    | [] => simp [encode.encodeList]
    | x :: tl =>
      simp only [valWfB.valListB, Bool.and_eq_true] at hl
      have hx := minWireBytes_le_encode elem x hwf hl.1
      have hxs := encodeList_size_ge elem tl hwf hl.2
      simp only [encode.encodeList, ByteArray.size_append, List.length_cons, Nat.succ_mul]; omega
  termination_by (sizeOf elem, sizeOf xs + 1)

  private theorem encodeStruct_size_ge (fs : List (String × ResolvedTy)) (vs : List BareVal)
      (hwf : ResolvedTy.wfB.wfFieldList fs = true) (hvs : valWfB.valStructB fs vs = true) :
      ResolvedTy.minWireBytes.sumFieldMinBytes fs ≤
        (encode.encodeStruct fs vs).size := by match fs, vs with
    | [], [] => simp [ResolvedTy.minWireBytes.sumFieldMinBytes, encode.encodeStruct]
    | (_, ft) :: fst, v :: vst =>
      simp only [ResolvedTy.wfB.wfFieldList, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [valWfB.valStructB, Bool.and_eq_true] at hvs
      have hf := minWireBytes_le_encode ft v hwf.1.2 hvs.1
      have hfs := encodeStruct_size_ge fst vst hwf.2 hvs.2
      simp only [ResolvedTy.minWireBytes.sumFieldMinBytes, encode.encodeStruct,
        ByteArray.size_append]; omega
    | [], _ :: _ => simp only [valWfB.valStructB] at hvs; cases hvs
    | _ :: _, [] => simp only [valWfB.valStructB] at hvs; cases hvs
  termination_by (sizeOf fs, 0)
end

private theorem list_len_le_encodeList {elem : ResolvedTy} {xs : List BareVal}
    (hwf : elem.Wf) (hne : elem ≠ .void) (hl : valWfB.valListB elem xs = true) :
    xs.length ≤ (encode.encodeList elem xs).size := by
  have h1 := encodeList_size_ge elem xs hwf hl
  have hpos := minWireBytes_pos_of_ne_void hwf hne
  have hmul : xs.length * 1 ≤ xs.length * elem.minWireBytes := Nat.mul_le_mul_left xs.length hpos
  omega

private theorem map_len_le_encodeMap {key : KeyTy} {val : ResolvedTy} :
    ∀ {kvs : List (BareVal × BareVal)},
      valWfB.valMapB key val kvs = true → kvs.length ≤ (encode.encodeMap key val kvs).size
  | [], _ => by simp [encode.encodeMap]
  | (_, _) :: _, hm => by
    simp only [valWfB.valMapB, Bool.and_eq_true] at hm
    have hk := encodeKey_size_pos hm.1.1
    have hrest := map_len_le_encodeMap hm.2
    simp only [encode.encodeMap, ByteArray.size_append, List.length_cons]
    omega

mutual
  /-- Generalized round-trip theorem for any well-formed `t` and well-typed `v` (`<= std3`). -/
  theorem decodeAt_encode_append (t : ResolvedTy) (v : BareVal)
      (hwf : t.Wf) (hwt : WellTyped t v) (bs0 bs1 : ByteArray) :
      decodeAt t (bs0 ++ encode t v ++ bs1) bs0.size =
        some (v, bs0.size + (encode t v).size) := by match t with
    | .uint => exact decodeKey_resolved_rt (k := .uint) hwt bs0 bs1
    | .int => exact decodeKey_resolved_rt (k := .int) hwt bs0 bs1
    | .u8 => exact decodeKey_resolved_rt (k := .u8) hwt bs0 bs1
    | .u16 => exact decodeKey_resolved_rt (k := .u16) hwt bs0 bs1
    | .u32 => exact decodeKey_resolved_rt (k := .u32) hwt bs0 bs1
    | .u64 => exact decodeKey_resolved_rt (k := .u64) hwt bs0 bs1
    | .i8 => exact decodeKey_resolved_rt (k := .i8) hwt bs0 bs1
    | .i16 => exact decodeKey_resolved_rt (k := .i16) hwt bs0 bs1
    | .i32 => exact decodeKey_resolved_rt (k := .i32) hwt bs0 bs1
    | .i64 => exact decodeKey_resolved_rt (k := .i64) hwt bs0 bs1
    | .f32 =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i b
      simpa [decodeAt, encode, encodeU32, encodeFixedLE_size] using
        decodeU32At_encodeU32_append b bs0 bs1
    | .f64 =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i b
      simpa [decodeAt, encode, encodeU64, encodeFixedLE_size] using
        decodeU64At_encodeU64_append b bs0 bs1
    | .bool => exact decodeKey_resolved_rt (k := .bool) hwt bs0 bs1
    | .str => exact decodeKey_resolved_rt (k := .str) hwt bs0 bs1
    | .data none =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i bs
      have hlt : bs.size < 2 ^ 64 := by simpa [u64Limit] using of_decide_eq_true hwt
      have hlen_nat : (UInt64.ofNat bs.size).toNat = bs.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat bs.size) bs0 (bs ++ bs1)
      have hextr := ba_extract2 bs0 (encodeUint (UInt64.ofNat bs.size)) bs bs1
      have hbd : bs0.size + (encodeUint (UInt64.ofNat bs.size)).size + bs.size ≤
          (bs0 ++ encodeUint (UInt64.ofNat bs.size) ++ (bs ++ bs1)).size := by
        simp only [ByteArray.size_append]; omega
      rw [decodeAt, encode, ba_split2, hu]; dsimp only; rw [hlen_nat]
      simp only [hbd, ↓reduceIte, hextr]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .data (some n) =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i bs
      have hsz : bs.size = n.toNat := beq_iff_eq.mp hwt
      have hextr : (bs0 ++ bs ++ bs1).extract bs0.size (bs0.size + n.toNat) = bs :=
        hsz ▸ byteArray_extract_slice bs0 bs bs1
      have hbd : bs0.size + n.toNat ≤ (bs0 ++ bs ++ bs1).size := by
        simp only [ByteArray.size_append, hsz]; omega
      rw [decodeAt, encode]; simp only [hbd, ↓reduceIte, hextr, hsz]
    | .void =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      rw [decodeAt, encode]; simp only [hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
    | .enum vs => exact decodeKey_resolved_rt (k := .enum vs) hwt bs0 bs1
    | .optional inner =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i o
      cases o with
      | none =>
        have hlt : bs0.size < (bs0 ++ [0].toByteArray ++ bs1).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hget := ba_getElem_byte 0 bs0 bs1 hlt
        rw [decodeAt, encode]
        simp only [hlt, ↓reduceDIte, hget, beq_self_eq_true, ↓reduceIte,
          List.size_toByteArray, List.length_singleton]
      | some x =>
        have hinner_wf : inner.Wf := by
          simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true] at hwf; exact hwf.2
        have hx_wt : WellTyped inner x := by simpa [WellTyped, valWfB] using hwt
        have hlt : bs0.size < (bs0 ++ ([1].toByteArray ++ encode inner x) ++ bs1).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hlt2 : 0 < ([1].toByteArray ++ encode inner x).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hget : (bs0 ++ ([1].toByteArray ++ encode inner x) ++ bs1)[bs0.size]'hlt = 1 := by
          have h0 :=
            byteArray_getElem_append_mid bs0 ([1].toByteArray ++ encode inner x) bs1 0 hlt2
          rw [ByteArray.getElem_append_left (by decide : 0 < [1].toByteArray.size)] at h0
          simpa using h0
        have ih := decodeAt_encode_append inner x hinner_wf hx_wt (bs0 ++ [1].toByteArray) bs1
        rw [ByteArray.size_append, List.size_toByteArray, List.length_singleton,
          ← ba_split2' bs0 [1].toByteArray (encode inner x) bs1,
          ← ba_split2 bs0 [1].toByteArray (encode inner x) bs1] at ih
        rw [decodeAt, encode]; simp only [hlt, ↓reduceDIte]
        simp only [hget, beq_false_of_ne (by decide : (1 : UInt8) ≠ 0), Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true, ih, ByteArray.size_append, List.size_toByteArray,
          List.length_singleton, Nat.add_assoc]
    | .list elem none =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i xs
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwt
      have helem_ne : elem ≠ .void := fun hz => by subst hz; simp [ResolvedTy.isVoidB] at hwf
      have hcnt_lt : xs.length < 2 ^ 64 := by simpa [u64Limit] using hwt.1
      have hcnt_nat : (UInt64.ofNat xs.length).toNat = xs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcnt_lt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat xs.length) bs0
        (encode.encodeList elem xs ++ bs1)
      have hlen_bd := list_len_le_encodeList hwf.1.2 helem_ne hwt.2
      have hguard : xs.length ≤
          (bs0 ++ encodeUint (UInt64.ofNat xs.length) ++
            (encode.encodeList elem xs ++ bs1)).size -
          (bs0.size + (encodeUint (UInt64.ofNat xs.length)).size) := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeListAt_encode_append elem xs hwf.1.2 hwt.2
        (bs0 ++ encodeUint (UInt64.ofNat xs.length)) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint (UInt64.ofNat xs.length))
        (encode.encodeList elem xs) bs1] at hrec
      rw [decodeAt, encode, ba_split2, hu]; dsimp only; rw [hcnt_nat]
      simp only [hguard, ↓reduceIte, hrec]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .list elem (some n) =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i xs
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [Bool.and_eq_true, beq_iff_eq] at hwt
      have helem_ne : elem ≠ .void := fun hz => by subst hz; simp [ResolvedTy.isVoidB] at hwf
      have hlen_bd := list_len_le_encodeList hwf.1.2 helem_ne hwt.2
      have hguard : n.toNat ≤ (bs0 ++ encode.encodeList elem xs ++ bs1).size - bs0.size := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeListAt_encode_append elem xs hwf.1.2 hwt.2 bs0 bs1
      rw [decodeAt, encode]; simp only [hguard, ↓reduceIte]; rw [← hwt.1, hrec]
    | .map key val =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i kvs
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwt
      have hcnt_lt : kvs.length < 2 ^ 64 := by simpa [u64Limit] using hwt.1.1
      have hcnt_nat : (UInt64.ofNat kvs.length).toNat = kvs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcnt_lt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat kvs.length) bs0
        (encode.encodeMap key val kvs ++ bs1)
      have hlen_bd := map_len_le_encodeMap hwt.2
      have hguard : kvs.length ≤
          (bs0 ++ encodeUint (UInt64.ofNat kvs.length) ++
            (encode.encodeMap key val kvs ++ bs1)).size -
          (bs0.size + (encodeUint (UInt64.ofNat kvs.length)).size) := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeMapAt_encode_append key val kvs hwf.2 hwt.2
        (bs0 ++ encodeUint (UInt64.ofNat kvs.length)) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint (UInt64.ofNat kvs.length))
        (encode.encodeMap key val kvs) bs1] at hrec
      rw [decodeAt, encode, ba_split2, hu]; dsimp only; rw [hcnt_nat]
      simp only [hguard, ↓reduceIte, hrec]
      simp only [hwt.1.2, ↓reduceIte, ByteArray.size_append, Nat.add_assoc]
    | .union arms =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i tag payload
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfUnionArmsB,
        Bool.and_eq_true] at hwf
      have hu := decodeUintAt_encodeUint_append tag bs0 (encode.encodeUnion tag payload arms ++ bs1)
      have harm := decodeUnionArms_encode_append tag payload arms hwf.2 hwt
        (bs0 ++ encodeUint tag) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint tag)
        (encode.encodeUnion tag payload arms) bs1] at harm
      rw [decodeAt, encode]
      rw [ba_split2, hu]
      simp only [harm, ByteArray.size_append, Nat.add_assoc]
    | .struct fields =>
      cases v <;> simp only [WellTyped, valWfB] at hwt <;> try exact absurd hwt Bool.false_ne_true
      rename_i vs
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfStructFieldsB,
        Bool.and_eq_true] at hwf
      have hrec := decodeStructFields_encode_append fields vs hwf.2 hwt bs0 bs1
      rw [decodeAt, encode]
      rw [hrec]
  termination_by (sizeOf t, 0)

  private theorem decodeListAt_encode_append (elem : ResolvedTy) (xs : List BareVal)
      (hwf : elem.Wf) (hl : valWfB.valListB elem xs = true) (bs0 bs1 : ByteArray) :
      decodeListAt elem xs.length (bs0 ++ encode.encodeList elem xs ++ bs1) bs0.size =
        some (xs, bs0.size + (encode.encodeList elem xs).size) := by
    match xs with
    | [] =>
      have hle : bs0.size ≤ (bs0 ++ encode.encodeList elem [] ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      simp [decodeListAt, encode.encodeList]
    | x :: tl =>
      simp only [valWfB.valListB, Bool.and_eq_true] at hl
      have hx := decodeAt_encode_append elem x hwf hl.1 bs0 (encode.encodeList elem tl ++ bs1)
      have hxs := decodeListAt_encode_append elem tl hwf hl.2 (bs0 ++ encode elem x) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encode elem x)
        (encode.encodeList elem tl) bs1] at hxs
      unfold decodeListAt
      simp only [List.length_cons, encode.encodeList]
      rw [ba_split2, hx]
      dsimp only
      rw [hxs]
      simp only [ByteArray.size_append, Nat.add_assoc]
  termination_by (sizeOf elem, sizeOf xs + 1)

  private theorem decodeMapAt_encode_append (key : KeyTy) (val : ResolvedTy)
      (kvs : List (BareVal × BareVal)) (hwf : val.Wf)
      (hm : valWfB.valMapB key val kvs = true) (bs0 bs1 : ByteArray) :
      decodeMapAt key val kvs.length (bs0 ++ encode.encodeMap key val kvs ++ bs1) bs0.size =
        some (kvs, bs0.size + (encode.encodeMap key val kvs).size) := by
    match kvs with
    | [] =>
      simp [decodeMapAt, encode.encodeMap]
    | (kv, vv) :: rest =>
      simp only [valWfB.valMapB, Bool.and_eq_true] at hm
      have hk := decodeKeyAt_encodeKey_append hm.1.1 bs0
        (encode val vv ++ encode.encodeMap key val rest ++ bs1)
      have hv := decodeAt_encode_append val vv hwf hm.1.2 (bs0 ++ encodeKey key kv)
        (encode.encodeMap key val rest ++ bs1)
      rw [ByteArray.size_append] at hv
      have hrest := decodeMapAt_encode_append key val rest hwf hm.2
        ((bs0 ++ encodeKey key kv) ++ encode val vv) bs1
      rw [ByteArray.size_append, ByteArray.size_append] at hrest
      have hassoc :
          bs0 ++ (encodeKey key kv ++ encode val vv ++ encode.encodeMap key val rest) ++ bs1 =
          bs0 ++ encodeKey key kv ++ (encode val vv ++ encode.encodeMap key val rest ++ bs1) := by
        simp only [ByteArray.append_assoc]
      have hassoc2 :
          bs0 ++ encodeKey key kv ++ (encode val vv ++ encode.encodeMap key val rest ++ bs1) =
          (bs0 ++ encodeKey key kv) ++ encode val vv ++ (encode.encodeMap key val rest ++ bs1) := by
        simp only [ByteArray.append_assoc]
      have hassoc3 : (bs0 ++ encodeKey key kv) ++ encode val vv ++
          (encode.encodeMap key val rest ++ bs1) =
          ((bs0 ++ encodeKey key kv) ++ encode val vv) ++ encode.encodeMap key val rest ++ bs1 := by
        simp only [ByteArray.append_assoc]
      unfold decodeMapAt; simp only [List.length_cons, encode.encodeMap]
      rw [hassoc, hk]; dsimp only; rw [hassoc2, hv]; dsimp only; rw [hassoc3, hrest]
      simp only [ByteArray.size_append, Nat.add_assoc]
  termination_by (sizeOf val, sizeOf kvs + 1)

  private theorem decodeUnionArms_encode_append (tag : UInt64) (payload : BareVal)
      (arms : List (UInt64 × ResolvedTy)) (hwf : ResolvedTy.wfB.wfArmList arms = true)
      (hu : valWfB.valUnionB tag payload arms = true) (bs0 bs1 : ByteArray) :
      decodeUnionArms tag arms (bs0 ++ encode.encodeUnion tag payload arms ++ bs1) bs0.size =
        some (.union tag payload, bs0.size + (encode.encodeUnion tag payload arms).size) := by
    match arms with
    | [] => simp [valWfB.valUnionB] at hu
    | (t, ty) :: rest =>
      simp only [ResolvedTy.wfB.wfArmList, Bool.and_eq_true] at hwf
      unfold valWfB.valUnionB at hu; unfold decodeUnionArms encode.encodeUnion
      by_cases hteq : t = tag
      · have hbeq : (t == tag) = true := beq_iff_eq.mpr hteq
        simp only [hbeq, ↓reduceIte] at hu ⊢
        rw [decodeAt_encode_append ty payload hwf.1 hu bs0 bs1]
      · have hbeq : (t == tag) = false := beq_false_of_ne hteq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        exact decodeUnionArms_encode_append tag payload rest hwf.2 hu bs0 bs1
  termination_by (sizeOf arms, 0)

  private theorem decodeStructFields_encode_append (fs : List (String × ResolvedTy))
      (vs : List BareVal) (hwf : ResolvedTy.wfB.wfFieldList fs = true)
      (hvs : valWfB.valStructB fs vs = true) (bs0 bs1 : ByteArray) :
      decodeStructFields fs (bs0 ++ encode.encodeStruct fs vs ++ bs1) bs0.size =
        some (vs, bs0.size + (encode.encodeStruct fs vs).size) := by match fs, vs with
    | [], [] => simp [decodeStructFields, encode.encodeStruct]
    | (_, ft) :: fst, v :: vst =>
      simp only [ResolvedTy.wfB.wfFieldList, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [valWfB.valStructB, Bool.and_eq_true] at hvs
      have hf := decodeAt_encode_append ft v hwf.1.2 hvs.1 bs0 (encode.encodeStruct fst vst ++ bs1)
      have hfs := decodeStructFields_encode_append fst vst hwf.2 hvs.2 (bs0 ++ encode ft v) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encode ft v)
        (encode.encodeStruct fst vst) bs1] at hfs
      unfold decodeStructFields encode.encodeStruct
      rw [ba_split2, hf]; dsimp only; rw [hfs]; simp only [ByteArray.size_append, Nat.add_assoc]
    | [], _ :: _ => simp only [valWfB.valStructB] at hvs; cases hvs
    | _ :: _, [] => simp only [valWfB.valStructB] at hvs; cases hvs
  termination_by (sizeOf fs, 0)
end

/-- Standalone wire round-trip: decoding `encode t v` at offset `0` recovers `(v, size)`. -/
theorem decode_encode {t : ResolvedTy} {v : BareVal} (hwf : t.Wf) (hwt : WellTyped t v) :
    decodeAt t (encode t v) 0 = some (v, (encode t v).size) := by
  simpa using decodeAt_encode_append t v hwf hwt ByteArray.empty ByteArray.empty

/-- Whole-buffer round-trip: `decodeExact t (encode t v) = some v` (`<= std3`). -/
theorem decodeExact_encode {t : ResolvedTy} {v : BareVal} (hwf : t.Wf) (hwt : WellTyped t v) :
    decodeExact t (encode t v) = some v := by simp [decodeExact, decode_encode hwf hwt]

mutual
  /-- Complete canonicality of `decodeAt`: accepted wire slices imply `WellTyped` and
  re-encode identically to `bs.extract pos endPos` (`<= std3`). -/
  theorem encode_of_decodeAt (t : ResolvedTy) (bs : ByteArray) (pos endPos : Nat)
      (v : BareVal) (hwf : t.Wf) (h : decodeAt t bs pos = some (v, endPos)) :
      WellTyped t v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode t v := by
    match t with
    | .uint => exact decodeKey_resolved_canon (k := .uint) h
    | .int => exact decodeKey_resolved_canon (k := .int) h
    | .u8 => exact decodeKey_resolved_canon (k := .u8) h
    | .u16 => exact decodeKey_resolved_canon (k := .u16) h
    | .u32 => exact decodeKey_resolved_canon (k := .u32) h
    | .u64 => exact decodeKey_resolved_canon (k := .u64) h
    | .i8 => exact decodeKey_resolved_canon (k := .i8) h
    | .i16 => exact decodeKey_resolved_canon (k := .i16) h
    | .i32 => exact decodeKey_resolved_canon (k := .i32) h
    | .i64 => exact decodeKey_resolved_canon (k := .i64) h
    | .f32 =>
      rw [decodeAt] at h; dsimp only at h
      rcases wrap_canon (fun hd => by
        rcases encodeU32_of_decodeU32At hd with ⟨rfl, h2, hex⟩; exact ⟨by omega, h2, hex⟩) h with
        ⟨x, rfl, h1, h2, hex⟩
      exact ⟨by simp [WellTyped, valWfB], Nat.le_of_lt h1, h2, by simpa [encode] using hex⟩
    | .f64 =>
      rw [decodeAt] at h; dsimp only at h
      rcases wrap_canon (fun hd => by
        rcases encodeU64_of_decodeU64At hd with ⟨rfl, h2, hex⟩; exact ⟨by omega, h2, hex⟩) h with
        ⟨x, rfl, h1, h2, hex⟩
      exact ⟨by simp [WellTyped, valWfB], Nat.le_of_lt h1, h2, by simpa [encode] using hex⟩
    | .bool => exact decodeKey_resolved_canon (k := .bool) h
    | .str => exact decodeKey_resolved_canon (k := .str) h
    | .data none =>
      rw [decodeAt] at h
      cases hd : decodeUintAt bs pos with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨len, dataPos⟩
        simp only [hd] at h; by_cases hbd : dataPos + len.toNat ≤ bs.size
        · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexLen⟩
          have hsz : (bs.extract dataPos (dataPos + len.toNat)).size = len.toNat := by
            simp [ByteArray.size_extract]; omega
          have hlt64 : (bs.extract dataPos (dataPos + len.toNat)).size < u64Limit := by
            rw [hsz]; exact len.toNat_lt
          have hlen_eq : UInt64.ofNat (bs.extract dataPos (dataPos + len.toNat)).size = len := by
            rw [hsz]; exact UInt64.ofNat_toNat
          refine ⟨by simpa [WellTyped, valWfB] using hlt64, by omega, hbd, ?_⟩
          rw [encode]
          rw [ByteArray.extract_eq_extract_append_extract dataPos (by omega) (by omega),
            hexLen, hlen_eq]
        · simp [hbd] at h
    | .data (some n) =>
      rw [decodeAt] at h; by_cases hbd : pos + n.toNat ≤ bs.size
      · simp only [hbd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hsz : (bs.extract pos (pos + n.toNat)).size = n.toNat := by
          simp [ByteArray.size_extract]; omega
        exact ⟨by simp [WellTyped, valWfB, hsz], by omega, hbd, by simp [encode]⟩
      · simp [hbd] at h
    | .void =>
      rw [decodeAt] at h; by_cases hle : pos ≤ bs.size
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simp [WellTyped, valWfB], Nat.le_refl pos, hle, by simp [encode]⟩
      · simp [hle] at h
    | .enum vs => exact decodeKey_resolved_canon (k := .enum vs) h
    | .optional inner =>
      have hinner_wf : inner.Wf := by
        simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true] at hwf; exact hwf.2
      rw [decodeAt] at h; by_cases hpos : pos < bs.size
      · simp only [hpos, ↓reduceDIte] at h; by_cases h0 : bs[pos] = 0
        · simp only [beq_iff_eq.mpr h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; refine ⟨by simp [WellTyped, valWfB], Nat.le_succ pos, hpos, ?_⟩
          rw [ByteArray.extract_add_one hpos, h0]; simp [encode]
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h1 : bs[pos] = 1
          · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at h
            cases hd : decodeAt inner bs (pos + 1) with
            | none => simp [hd] at h
            | some p =>
              rcases p with ⟨x, e⟩
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              rcases encode_of_decodeAt inner bs (pos + 1) e x hinner_wf hd with
                ⟨hxwt, hle1, hle2, hex⟩
              refine ⟨by simpa [WellTyped, valWfB] using hxwt, by omega, hle2, ?_⟩
              rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (by omega) hle1,
                ByteArray.extract_add_one hpos, h1, hex]; simp [encode]
          · simp [beq_false_of_ne h1] at h
      · simp [hpos] at h
    | .list elem none =>
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      rw [decodeAt] at h
      cases hd : decodeUintAt bs pos with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨count, itemsPos⟩
        simp only [hd] at h; by_cases hbd : count.toNat ≤ bs.size - itemsPos
        · simp only [hbd, ↓reduceIte] at h
          cases hl : decodeListAt elem count.toNat bs itemsPos with
          | none => simp [hl] at h
          | some q =>
            rcases q with ⟨xs, e⟩
            simp only [hl, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexCnt⟩
            rcases encode_of_decodeListAt elem bs count.toNat itemsPos e xs hwf.1.2 hl with
              ⟨hxs_len, hxs_wt, hpos1, hle1, hexList⟩
            have hlt64 : xs.length < u64Limit := hxs_len ▸ count.toNat_lt
            have hcnt_eq : UInt64.ofNat xs.length = count := hxs_len ▸ UInt64.ofNat_toNat
            refine ⟨by simp [WellTyped, valWfB, hlt64, hxs_wt], by omega, hle1, ?_⟩
            rw [ByteArray.extract_eq_extract_append_extract itemsPos (by omega) hpos1,
              hexCnt, hexList, ← hcnt_eq]; simp [encode]
        · simp [hbd] at h
    | .list elem (some n) =>
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      rw [decodeAt] at h; by_cases hbd : n.toNat ≤ bs.size - pos
      · simp only [hbd, ↓reduceIte] at h
        cases hl : decodeListAt elem n.toNat bs pos with
        | none => simp [hl] at h
        | some q =>
          rcases q with ⟨xs, e⟩
          simp only [hl, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases encode_of_decodeListAt elem bs n.toNat pos e xs hwf.1.2 hl with
            ⟨hxs_len, hxs_wt, hpos1, hle1, hexList⟩
          exact ⟨by simp [WellTyped, valWfB, hxs_len, hxs_wt], hpos1, hle1,
            by simpa [encode] using hexList⟩
      · simp [hbd] at h
    | .map key val =>
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, Bool.and_eq_true] at hwf; rw [decodeAt] at h
      cases hd : decodeUintAt bs pos with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨count, itemsPos⟩
        simp only [hd] at h; by_cases hbd : count.toNat ≤ bs.size - itemsPos
        · simp only [hbd, ↓reduceIte] at h
          cases hm : decodeMapAt key val count.toNat bs itemsPos with
          | none => simp [hm] at h
          | some q =>
            rcases q with ⟨kvs, e⟩; simp only [hm] at h
            by_cases hnd : hasNoDupsB (kvs.map Prod.fst) = true
            · simp only [hnd, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexCnt⟩
              rcases encode_of_decodeMapAt key val bs count.toNat itemsPos e kvs hwf.2 hm with
                ⟨hkvs_len, hkvs_wt, hpos1, hle1, hexMap⟩
              have hlt64 : kvs.length < u64Limit := hkvs_len ▸ count.toNat_lt
              have hcnt_eq : UInt64.ofNat kvs.length = count := hkvs_len ▸ UInt64.ofNat_toNat
              refine ⟨by simp [WellTyped, valWfB, hlt64, hnd, hkvs_wt], by omega, hle1, ?_⟩
              rw [ByteArray.extract_eq_extract_append_extract itemsPos (by omega) hpos1,
                hexCnt, hexMap, ← hcnt_eq]; simp [encode]
            · have hnd' : hasNoDupsB (kvs.map Prod.fst) = false := by
                cases hb : hasNoDupsB (kvs.map Prod.fst) <;> simp_all
              simp [hnd'] at h
        · simp [hbd] at h
    | .union arms =>
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfUnionArmsB,
        Bool.and_eq_true] at hwf
      rw [decodeAt] at h
      cases hd : decodeUintAt bs pos with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨tag, armPos⟩; simp only [hd] at h
        rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexTag⟩
        rcases encode_of_decodeUnionArms tag arms bs armPos endPos v hwf.2 h with
          ⟨payload, rfl, hwtU, hpos1, hle1, hexArm⟩
        refine ⟨by simpa [WellTyped, valWfB] using hwtU, by omega, hle1, ?_⟩
        rw [ByteArray.extract_eq_extract_append_extract armPos (by omega) hpos1, hexTag, hexArm]
        simp [encode]
    | .struct fields =>
      simp only [ResolvedTy.Wf, ResolvedTy.wfB, ResolvedTy.wfB.wfStructFieldsB,
        Bool.and_eq_true] at hwf
      rw [decodeAt] at h
      cases hs : decodeStructFields fields bs pos with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨vs, e⟩
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        rcases encode_of_decodeStructFields fields bs pos e vs hwf.2 hs with
          ⟨hwtS, h1, h2, hexS⟩
        exact ⟨by simpa [WellTyped, valWfB] using hwtS, h1, h2, by simpa [encode] using hexS⟩
  termination_by (sizeOf t, 0)

  private theorem encode_of_decodeListAt (elem : ResolvedTy) (bs : ByteArray)
      (n pos endPos : Nat) (xs : List BareVal) (hwf : elem.Wf)
      (h : decodeListAt elem n bs pos = some (xs, endPos)) :
      xs.length = n ∧ valWfB.valListB elem xs = true ∧
        pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode.encodeList elem xs := by
    match n with
    | 0 =>
      unfold decodeListAt at h; by_cases hle : pos ≤ bs.size
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, by simp [valWfB.valListB], Nat.le_refl pos, hle, by simp [encode.encodeList]⟩
      · simp [hle] at h
    | k + 1 =>
      unfold decodeListAt at h
      cases hx : decodeAt elem bs pos with
      | none => simp [hx] at h
      | some p =>
        rcases p with ⟨x, mid⟩; simp only [hx] at h
        cases hxs : decodeListAt elem k bs mid with
        | none => simp [hxs] at h
        | some q =>
          rcases q with ⟨tail, e⟩
          simp only [hxs, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases encode_of_decodeAt elem bs pos mid x hwf hx with ⟨hxwt, h1, _, hexX⟩
          rcases encode_of_decodeListAt elem bs k mid e tail hwf hxs with
            ⟨hlen, htwt, h2, hle, hexT⟩
          simp only [WellTyped] at hxwt
          refine ⟨by simp [hlen], by simp [valWfB.valListB, hxwt, htwt], by omega, hle, ?_⟩
          rw [ByteArray.extract_eq_extract_append_extract mid h1 h2, hexX, hexT]
          simp [encode.encodeList]
  termination_by (sizeOf elem, n + 1)

  private theorem encode_of_decodeMapAt (key : KeyTy) (val : ResolvedTy) (bs : ByteArray)
      (n pos endPos : Nat) (kvs : List (BareVal × BareVal)) (hwf : val.Wf)
      (h : decodeMapAt key val n bs pos = some (kvs, endPos)) :
      kvs.length = n ∧ valWfB.valMapB key val kvs = true ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeMap key val kvs := by match n with
    | 0 =>
      unfold decodeMapAt at h; by_cases hle : pos ≤ bs.size
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, by simp [valWfB.valMapB], Nat.le_refl pos, hle, by simp [encode.encodeMap]⟩
      · simp [hle] at h
    | k + 1 =>
      unfold decodeMapAt at h
      cases hk : decodeKeyAt key bs pos with
      | none => simp [hk] at h
      | some p1 =>
        rcases p1 with ⟨kv, mid1⟩; simp only [hk] at h
        cases hv : decodeAt val bs mid1 with
        | none => simp [hv] at h
        | some p2 =>
          rcases p2 with ⟨vv, mid2⟩; simp only [hv] at h
          cases hrest : decodeMapAt key val k bs mid2 with
          | none => simp [hrest] at h
          | some p3 =>
            rcases p3 with ⟨rest, e⟩
            simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases encodeKey_of_decodeKeyAt hk with ⟨hkwt, hlt1, _, hexK⟩
            rcases encode_of_decodeAt val bs mid1 mid2 vv hwf hv with ⟨hvwt, h2, _, hexV⟩
            rcases encode_of_decodeMapAt key val bs k mid2 e rest hwf hrest with
              ⟨hlen, hrwt, h3, hle, hexR⟩
            simp only [WellTyped] at hvwt
            refine ⟨by simp [hlen], by simp [valWfB.valMapB, hkwt, hvwt, hrwt], by omega, hle, ?_⟩
            rw [ByteArray.extract_eq_extract_append_extract mid2 (by omega) h3,
              ByteArray.extract_eq_extract_append_extract mid1 (by omega) h2, hexK, hexV, hexR]
            simp [encode.encodeMap]
  termination_by (sizeOf val, n + 1)

  private theorem encode_of_decodeUnionArms (tag : UInt64) (arms : List (UInt64 × ResolvedTy))
      (bs : ByteArray) (pos endPos : Nat) (v : BareVal)
      (hwf : ResolvedTy.wfB.wfArmList arms = true)
      (h : decodeUnionArms tag arms bs pos = some (v, endPos)) :
      ∃ payload : BareVal, v = .union tag payload ∧ valWfB.valUnionB tag payload arms = true ∧
        pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeUnion tag payload arms := by
    match arms with
    | [] => unfold decodeUnionArms at h; cases h
    | (t, ty) :: rest =>
      simp only [ResolvedTy.wfB.wfArmList, Bool.and_eq_true] at hwf
      unfold decodeUnionArms at h; by_cases hteq : t = tag
      · have hbeq : (t == tag) = true := beq_iff_eq.mpr hteq
        simp only [hbeq, ↓reduceIte] at h
        cases hd : decodeAt ty bs pos with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨payload, e⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases encode_of_decodeAt ty bs pos e payload hwf.1 hd with ⟨hwt, hpos1, hle, hex⟩
          simp only [WellTyped] at hwt
          exact ⟨payload, rfl, by simp [valWfB.valUnionB, hbeq, hwt],
            hpos1, hle, by simpa [encode.encodeUnion, hbeq] using hex⟩
      · have hbeq : (t == tag) = false := beq_false_of_ne hteq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        rcases encode_of_decodeUnionArms tag rest bs pos endPos v hwf.2 h with
          ⟨payload, rfl, hwtR, hpos1, hle, hexR⟩
        exact ⟨payload, rfl, by simp [valWfB.valUnionB, hbeq, hwtR],
          hpos1, hle, by simpa [encode.encodeUnion, hbeq] using hexR⟩
  termination_by (sizeOf arms, 0)

  private theorem encode_of_decodeStructFields (fs : List (String × ResolvedTy))
      (bs : ByteArray) (pos endPos : Nat) (vs : List BareVal)
      (hwf : ResolvedTy.wfB.wfFieldList fs = true)
      (h : decodeStructFields fs bs pos = some (vs, endPos)) :
      valWfB.valStructB fs vs = true ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeStruct fs vs := by match fs with
    | [] =>
      unfold decodeStructFields at h; by_cases hle : pos ≤ bs.size
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simp [valWfB.valStructB], Nat.le_refl pos, hle, by simp [encode.encodeStruct]⟩
      · simp [hle] at h
    | (_, ft) :: rest =>
      simp only [ResolvedTy.wfB.wfFieldList, Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeStructFields at h
      cases hd : decodeAt ft bs pos with
      | none => simp [hd] at h
      | some p =>
        rcases p with ⟨v, mid⟩; simp only [hd] at h
        cases hrest : decodeStructFields rest bs mid with
        | none => simp [hrest] at h
        | some q =>
          rcases q with ⟨tail, e⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          rcases encode_of_decodeAt ft bs pos mid v hwf.1.2 hd with ⟨hwt1, h1, _, hex1⟩
          rcases encode_of_decodeStructFields rest bs mid e tail hwf.2 hrest with
            ⟨hwtR, h2, hle, hexR⟩
          simp only [WellTyped] at hwt1
          refine ⟨by simp [valWfB.valStructB, hwt1, hwtR], by omega, hle, ?_⟩
          rw [ByteArray.extract_eq_extract_append_extract mid h1 h2, hex1, hexR]
          simp [encode.encodeStruct]
  termination_by (sizeOf fs, 0)
end

/-- Injectivity of `encode` on well-typed values (`decode_encode_inj`, `<= std3`). -/
theorem decode_encode_inj {t : ResolvedTy} {v1 v2 : BareVal}
    (hwf : t.Wf) (h1 : WellTyped t v1) (h2 : WellTyped t v2)
    (heq : encode t v1 = encode t v2) : v1 = v2 := by
  have hd1 := decode_encode hwf h1; have hd2 := decode_encode hwf h2
  rw [heq, hd2] at hd1; simp only [Option.some.injEq, Prod.mk.injEq] at hd1; exact hd1.1.symm

/-- Whole-buffer canonicality: `decodeExact t bs = some v` forces `WellTyped t v` and
`encode t v = bs` (`<= std3`). -/
theorem encode_of_decodeExact {t : ResolvedTy} {bs : ByteArray} {v : BareVal}
    (hwf : t.Wf) (h : decodeExact t bs = some v) : WellTyped t v ∧ encode t v = bs := by
  unfold decodeExact at h; cases hd : decodeAt t bs 0 with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨v', e⟩; simp only [hd] at h; by_cases heq : e = bs.size
    · simp only [beq_iff_eq.mpr heq, ↓reduceIte, Option.some.injEq] at h; subst h; subst heq
      rcases encode_of_decodeAt t bs 0 bs.size v' hwf hd with ⟨hwt, _, _, hex⟩
      exact ⟨hwt, by simpa using hex.symm⟩
    · simp [beq_false_of_ne heq] at h

/-- Exact bidirectional soundness + completeness + canonicality of `decodeExact` (`<= std3`). -/
theorem decodeExact_encode_iff {t : ResolvedTy} {bs : ByteArray} {v : BareVal} (hwf : t.Wf) :
    decodeExact t bs = some v ↔ WellTyped t v ∧ encode t v = bs :=
  ⟨encode_of_decodeExact hwf, fun ⟨hwt, heq⟩ => heq ▸ decodeExact_encode hwf hwt⟩

end LeanQbe.T.Frontend.Bare

end
