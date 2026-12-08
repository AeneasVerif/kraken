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

namespace LeanQbe.T.Frontend.Bare

@[expose] public section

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

end

public section

mutual
  /-- Structural Boolean equality on `BareVal` (including exact `ByteArray` octet comparison). -/
  def beqBareVal (a b : BareVal) : Bool :=
    match a with
    | .uint x => match b with | .uint y => x == y | _ => false
    | .int x => match b with | .int y => x == y | _ => false
    | .u8 x => match b with | .u8 y => x == y | _ => false
    | .u16 x => match b with | .u16 y => x == y | _ => false
    | .u32 x => match b with | .u32 y => x == y | _ => false
    | .u64 x => match b with | .u64 y => x == y | _ => false
    | .i8 x => match b with | .i8 y => x == y | _ => false
    | .i16 x => match b with | .i16 y => x == y | _ => false
    | .i32 x => match b with | .i32 y => x == y | _ => false
    | .i64 x => match b with | .i64 y => x == y | _ => false
    | .f32 x => match b with | .f32 y => x == y | _ => false
    | .f64 x => match b with | .f64 y => x == y | _ => false
    | .bool x => match b with | .bool y => x == y | _ => false
    | .str x => match b with | .str y => x == y | _ => false
    | .data x => match b with | .data y => x.data.toList == y.data.toList | _ => false
    | .void => match b with | .void => true | _ => false
    | .enum x => match b with | .enum y => x == y | _ => false
    | .optional x => match b with | .optional y => beqBareVal.beqOpt x y | _ => false
    | .list x => match b with | .list y => beqBareVal.beqList x y | _ => false
    | .map x => match b with | .map y => beqBareVal.beqPairs x y | _ => false
    | .union ta pa => match b with | .union tb pb => ta == tb && beqBareVal pa pb | _ => false
    | .struct x => match b with | .struct y => beqBareVal.beqList x y | _ => false
  termination_by sizeOf a

  def beqBareVal.beqOpt : Option BareVal → Option BareVal → Bool
    | none, none => true
    | some a, some b => beqBareVal a b
    | _, _ => false
  termination_by a => sizeOf a

  def beqBareVal.beqList : List BareVal → List BareVal → Bool
    | [], [] => true
    | a :: as, b :: bs => beqBareVal a b && beqBareVal.beqList as bs
    | _, _ => false
  termination_by a => sizeOf a

  def beqBareVal.beqPairs : List (BareVal × BareVal) → List (BareVal × BareVal) → Bool
    | [], [] => true
    | (ka, va) :: as, (kb, vb) :: bs =>
      beqBareVal ka kb && beqBareVal va vb && beqBareVal.beqPairs as bs
    | _, _ => false
  termination_by a => sizeOf a
end

instance : BEq BareVal := ⟨beqBareVal⟩

end

@[expose] public section

/-- Typing predicate for BARE `map` key types (`KeyTy`). -/
def valKeyB (k : KeyTy) (v : BareVal) : Bool :=
  match k with
  | .uint => match v with | .uint _ => true | _ => false
  | .int => match v with | .int _ => true | _ => false
  | .u8 => match v with | .u8 _ => true | _ => false
  | .u16 => match v with | .u16 _ => true | _ => false
  | .u32 => match v with | .u32 _ => true | _ => false
  | .u64 => match v with | .u64 _ => true | _ => false
  | .i8 => match v with | .i8 _ => true | _ => false
  | .i16 => match v with | .i16 _ => true | _ => false
  | .i32 => match v with | .i32 _ => true | _ => false
  | .i64 => match v with | .i64 _ => true | _ => false
  | .bool => match v with | .bool _ => true | _ => false
  | .str => match v with | .str s => decide (s.toUTF8.size < u64Limit) | _ => false
  | .enum vs => match v with | .enum tag => vs.any (fun p => p.2 == tag) | _ => false

/-- Check computable value well-typedness against a `ResolvedTy`. -/
def valWfB (t : ResolvedTy) (v : BareVal) : Bool :=
  match t with
  | .uint => match v with | .uint _ => true | _ => false
  | .int => match v with | .int _ => true | _ => false
  | .u8 => match v with | .u8 _ => true | _ => false
  | .u16 => match v with | .u16 _ => true | _ => false
  | .u32 => match v with | .u32 _ => true | _ => false
  | .u64 => match v with | .u64 _ => true | _ => false
  | .i8 => match v with | .i8 _ => true | _ => false
  | .i16 => match v with | .i16 _ => true | _ => false
  | .i32 => match v with | .i32 _ => true | _ => false
  | .i64 => match v with | .i64 _ => true | _ => false
  | .f32 => match v with | .f32 _ => true | _ => false
  | .f64 => match v with | .f64 _ => true | _ => false
  | .bool => match v with | .bool _ => true | _ => false
  | .str => match v with | .str s => decide (s.toUTF8.size < u64Limit) | _ => false
  | .data none => match v with | .data bs => decide (bs.size < u64Limit) | _ => false
  | .data (some n) => match v with | .data bs => bs.size == n.toNat | _ => false
  | .void => match v with | .void => true | _ => false
  | .enum vs => match v with | .enum tag => vs.any (fun p => p.2 == tag) | _ => false
  | .optional inner =>
    match v with
    | .optional none => true
    | .optional (some x) => valWfB inner x
    | _ => false
  | .list elem none =>
    match v with
    | .list xs => decide (xs.length < u64Limit) && valListB elem xs
    | _ => false
  | .list elem (some n) =>
    match v with
    | .list xs => (xs.length == n.toNat) && valListB elem xs
    | _ => false
  | .map key val =>
    match v with
    | .map kvs =>
      decide (kvs.length < u64Limit) && hasNoDupsB (kvs.map Prod.fst) && valMapB key val kvs
    | _ => false
  | .union arms =>
    match v with
    | .union tag payload => valUnionB tag payload arms
    | _ => false
  | .struct fields =>
    match v with
    | .struct vs => valStructB fields vs
    | _ => false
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
def encodeKey (k : KeyTy) (v : BareVal) : ByteArray :=
  match k with
  | .uint => match v with | .uint x => encodeUint x | _ => ByteArray.empty
  | .int => match v with | .int x => encodeInt x | _ => ByteArray.empty
  | .u8 => match v with | .u8 x => encodeU8 x | _ => ByteArray.empty
  | .u16 => match v with | .u16 x => encodeU16 x | _ => ByteArray.empty
  | .u32 => match v with | .u32 x => encodeU32 x | _ => ByteArray.empty
  | .u64 => match v with | .u64 x => encodeU64 x | _ => ByteArray.empty
  | .i8 => match v with | .i8 x => encodeI8 x | _ => ByteArray.empty
  | .i16 => match v with | .i16 x => encodeI16 x | _ => ByteArray.empty
  | .i32 => match v with | .i32 x => encodeI32 x | _ => ByteArray.empty
  | .i64 => match v with | .i64 x => encodeI64 x | _ => ByteArray.empty
  | .bool =>
    match v with
    | .bool false => [0].toByteArray
    | .bool true => [1].toByteArray
    | _ => ByteArray.empty
  | .str =>
    match v with
    | .str s => encodeUint (UInt64.ofNat s.toUTF8.size) ++ s.toUTF8
    | _ => ByteArray.empty
  | .enum _ => match v with | .enum tag => encodeUint tag | _ => ByteArray.empty

/-- Canonical wire encoder for BARE values (`draft-devault-bare-15` §3). -/
def encode (t : ResolvedTy) (v : BareVal) : ByteArray :=
  match t with
  | .uint => match v with | .uint x => encodeUint x | _ => ByteArray.empty
  | .int => match v with | .int x => encodeInt x | _ => ByteArray.empty
  | .u8 => match v with | .u8 x => encodeU8 x | _ => ByteArray.empty
  | .u16 => match v with | .u16 x => encodeU16 x | _ => ByteArray.empty
  | .u32 => match v with | .u32 x => encodeU32 x | _ => ByteArray.empty
  | .u64 => match v with | .u64 x => encodeU64 x | _ => ByteArray.empty
  | .i8 => match v with | .i8 x => encodeI8 x | _ => ByteArray.empty
  | .i16 => match v with | .i16 x => encodeI16 x | _ => ByteArray.empty
  | .i32 => match v with | .i32 x => encodeI32 x | _ => ByteArray.empty
  | .i64 => match v with | .i64 x => encodeI64 x | _ => ByteArray.empty
  | .f32 => match v with | .f32 bits => encodeU32 bits | _ => ByteArray.empty
  | .f64 => match v with | .f64 bits => encodeU64 bits | _ => ByteArray.empty
  | .bool =>
    match v with
    | .bool false => [0].toByteArray
    | .bool true => [1].toByteArray
    | _ => ByteArray.empty
  | .str =>
    match v with
    | .str s => encodeUint (UInt64.ofNat s.toUTF8.size) ++ s.toUTF8
    | _ => ByteArray.empty
  | .data none =>
    match v with
    | .data bs => encodeUint (UInt64.ofNat bs.size) ++ bs
    | _ => ByteArray.empty
  | .data (some _) => match v with | .data bs => bs | _ => ByteArray.empty
  | .void => ByteArray.empty
  | .enum _ => match v with | .enum tag => encodeUint tag | _ => ByteArray.empty
  | .optional inner =>
    match v with
    | .optional none => [0].toByteArray
    | .optional (some x) => [1].toByteArray ++ encode inner x
    | _ => ByteArray.empty
  | .list elem none =>
    match v with
    | .list xs => encodeUint (UInt64.ofNat xs.length) ++ encodeList elem xs
    | _ => ByteArray.empty
  | .list elem (some _) => match v with | .list xs => encodeList elem xs | _ => ByteArray.empty
  | .map key val =>
    match v with
    | .map kvs => encodeUint (UInt64.ofNat kvs.length) ++ encodeMap key val kvs
    | _ => ByteArray.empty
  | .union arms =>
    match v with
    | .union tag payload => encodeUint tag ++ encodeUnion tag payload arms
    | _ => ByteArray.empty
  | .struct fields => match v with | .struct vs => encodeStruct fields vs | _ => ByteArray.empty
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

end

/-! ### `BEq`, `LawfulBEq`, and `DecidableEq BareVal` -/

private theorem byteArray_beq_iff (a b : ByteArray) :
    (a.data.toList == b.data.toList) = true ↔ a = b := by
  rw [beq_iff_eq]; exact ⟨fun h => ByteArray.ext (Array.ext' h), fun h => h ▸ rfl⟩

mutual
  public theorem bareVal_eq_of_beq (a b : BareVal) (h : beqBareVal a b = true) : a = b := by
    unfold beqBareVal at h
    cases a <;> (
      dsimp only at h
      split at h
      · first
        | (simp only [beq_iff_eq] at h; rw [h])
        | (rw [(byteArray_beq_iff _ _).mp h])
        | exact congrArg BareVal.optional (opt_eq_of_beq _ _ h)
        | exact congrArg BareVal.list (list_eq_of_beq _ _ h)
        | exact congrArg BareVal.map (pairs_eq_of_beq _ _ h)
        | exact congrArg BareVal.struct (list_eq_of_beq _ _ h)
        | (simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, bareVal_eq_of_beq _ _ h.2])
        | rfl
      · cases h)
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
  public theorem beq_of_bareVal_eq (a : BareVal) : beqBareVal a a = true := by match a with
    | .uint _ | .int _ | .u8 _ | .u16 _ | .u32 _ | .u64 _
    | .i8 _ | .i16 _ | .i32 _ | .i64 _ | .f32 _ | .f64 _
    | .bool _ | .str _ | .enum _ =>
      unfold beqBareVal; dsimp only; exact beq_self_eq_true _
    | .void => unfold beqBareVal; rfl
    | .data d => unfold beqBareVal; dsimp only; exact (byteArray_beq_iff d d).mpr rfl
    | .optional none => unfold beqBareVal beqBareVal.beqOpt; rfl
    | .optional (some x) => unfold beqBareVal beqBareVal.beqOpt; exact beq_of_bareVal_eq x
    | .list xs => unfold beqBareVal; dsimp only; exact list_beq_refl xs
    | .map kvs => unfold beqBareVal; dsimp only; exact pairs_beq_refl kvs
    | .union _ p =>
      unfold beqBareVal; dsimp only; rw [beq_self_eq_true, Bool.true_and]; exact beq_of_bareVal_eq p
    | .struct xs => unfold beqBareVal; dsimp only; exact list_beq_refl xs
  termination_by sizeOf a

  private theorem list_beq_refl (xs : List BareVal) :
      beqBareVal.beqList xs xs = true := by match xs with
    | [] => unfold beqBareVal.beqList; rfl
    | x :: tl =>
      unfold beqBareVal.beqList; rw [Bool.and_eq_true]
      exact ⟨beq_of_bareVal_eq x, list_beq_refl tl⟩
  termination_by sizeOf xs

  private theorem pairs_beq_refl (kvs : List (BareVal × BareVal)) :
      beqBareVal.beqPairs kvs kvs = true := by match kvs with
    | [] => unfold beqBareVal.beqPairs; rfl
    | (k, v) :: tl =>
      unfold beqBareVal.beqPairs; simp only [Bool.and_eq_true]
      exact ⟨⟨beq_of_bareVal_eq k, beq_of_bareVal_eq v⟩, pairs_beq_refl tl⟩
  termination_by sizeOf kvs
end

public instance : LawfulBEq BareVal where
  eq_of_beq h := bareVal_eq_of_beq _ _ h
  rfl := beq_of_bareVal_eq _

/-- Constructive `DecidableEq BareVal` backed by `beqBareVal`. -/
public instance : DecidableEq BareVal := fun a b =>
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
public theorem encodeKey_size_pos {k : KeyTy} {v : BareVal} (h : valKeyB k v = true) :
    1 ≤ (encodeKey k v).size := by
  match k with
  | .uint =>
    dsimp only [valKeyB] at h; split at h <;> try cases h
    rename_i x; exact (encodeUint_size_bounds x).1
  | .int =>
    dsimp only [valKeyB] at h; split at h <;> try cases h
    rename_i x; exact (encodeUint_size_bounds (zigzagEncode x)).1
  | .bool =>
    dsimp only [valKeyB] at h; split at h <;> try cases h
    rename_i b; cases b <;> decide
  | .str =>
    dsimp only [valKeyB] at h; split at h <;> try cases h
    rename_i s
    have hb := (encodeUint_size_bounds (UInt64.ofNat s.toUTF8.size)).1
    dsimp only [encodeKey]; rw [ByteArray.size_append]; omega
  | .enum _ =>
    dsimp only [valKeyB] at h; split at h <;> try cases h
    rename_i tag; exact (encodeUint_size_bounds tag).1
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 =>
    dsimp only [valKeyB] at h; split at h <;> try cases h
    dsimp only [encodeKey, encodeU8, encodeU16, encodeU32, encodeU64,
      encodeI8, encodeI16, encodeI32, encodeI64]
    rw [encodeFixedLE_size]; decide

local macro "rt_fixed" thm:ident : tactic =>
  `(tactic|
    (dsimp only [decodeKeyAt, encodeKey, encodeU8, encodeU16, encodeU32, encodeU64,
       encodeI8, encodeI16, encodeI32, encodeI64]
     rw [encodeFixedLE_size]
     simpa [encodeU8, encodeU16, encodeU32, encodeU64,
       encodeI8, encodeI16, encodeI32, encodeI64] using $thm:ident _ _ _))

/-- Round-trip of key decoding right after arbitrary prefix `bs0` and suffix `bs1`. -/
public theorem decodeKeyAt_encodeKey_append {k : KeyTy} {v : BareVal} (hv : valKeyB k v = true)
    (bs0 bs1 : ByteArray) :
    decodeKeyAt k (bs0 ++ encodeKey k v ++ bs1) bs0.size =
      some (v, bs0.size + (encodeKey k v).size) := by
  match k with
  | .uint =>
    dsimp only [valKeyB] at hv; split at hv <;> try cases hv
    dsimp only [decodeKeyAt, encodeKey]; rw [decodeUintAt_encodeUint_append]; rfl
  | .int =>
    dsimp only [valKeyB] at hv; split at hv <;> try cases hv
    dsimp only [decodeKeyAt, encodeKey]; rw [decodeIntAt_encodeInt_append]; rfl
  | .u8 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeU8At_encodeU8_append
  | .u16 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeU16At_encodeU16_append
  | .u32 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeU32At_encodeU32_append
  | .u64 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeU64At_encodeU64_append
  | .i8 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeI8At_encodeI8_append
  | .i16 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeI16At_encodeI16_append
  | .i32 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeI32At_encodeI32_append
  | .i64 =>
    dsimp only [valKeyB] at hv; (split at hv <;> try cases hv)
    rt_fixed decodeI64At_encodeI64_append
  | .bool =>
    dsimp only [valKeyB] at hv; split at hv <;> try cases hv
    rename_i b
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
  | .str =>
    dsimp only [valKeyB] at hv; split at hv <;> try cases hv
    rename_i s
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
  | .enum _ =>
    dsimp only [valKeyB] at hv; split at hv <;> try cases hv
    rename_i tag
    unfold decodeKeyAt encodeKey; dsimp only
    rw [decodeUintAt_encodeUint_append tag bs0 bs1]; simp [hv]

local macro "canon_fixed" thm:ident h:ident : tactic =>
  `(tactic|
    (rcases wrap_canon_fixed (by decide) $thm:ident $h:ident with ⟨_, hvEq, h1, h2, hex⟩
     subst hvEq; exact ⟨rfl, h1, h2, hex⟩))

/-- Canonicality of `decodeKeyAt`: guarantees well-typedness, bounds, and exact slice. -/
public theorem encodeKey_of_decodeKeyAt {k : KeyTy} {bs : ByteArray} {pos endPos : Nat}
    {v : BareVal} (h : decodeKeyAt k bs pos = some (v, endPos)) :
    valKeyB k v = true ∧ pos < endPos ∧ endPos ≤ bs.size ∧
      bs.extract pos endPos = encodeKey k v := by
  cases k <;> dsimp only [decodeKeyAt] at h
  case uint =>
    rcases wrap_canon encodeUint_of_decodeUintAt h with ⟨x, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case int =>
    rcases wrap_canon encodeInt_of_decodeIntAt h with ⟨x, rfl, h1, h2, hex⟩
    exact ⟨rfl, h1, h2, hex⟩
  case u8 => canon_fixed encodeU8_of_decodeU8At h
  case u16 => canon_fixed encodeU16_of_decodeU16At h
  case u32 => canon_fixed encodeU32_of_decodeU32At h
  case u64 => canon_fixed encodeU64_of_decodeU64At h
  case i8 => canon_fixed encodeI8_of_decodeI8At h
  case i16 => canon_fixed encodeI16_of_decodeI16At h
  case i32 => canon_fixed encodeI32_of_decodeI32At h
  case i64 => canon_fixed encodeI64_of_decodeI64At h
  case bool =>
    by_cases hpos : pos < bs.size
    · simp only [hpos, ↓reduceDIte] at h; by_cases h0 : bs[pos] = 0
      · simp only [beq_iff_eq.mpr h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        refine ⟨rfl, Nat.lt_succ_self pos, hpos, ?_⟩
        rw [ByteArray.extract_add_one hpos, h0]; rfl
      · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h1 : bs[pos] = 1
        · simp only [beq_iff_eq.mpr h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨rfl, Nat.lt_succ_self pos, hpos, ?_⟩
          rw [ByteArray.extract_add_one hpos, h1]; rfl
        · simp [beq_false_of_ne h1] at h
    · simp [hpos] at h
  case str =>
    cases hd : decodeUintAt bs pos with
    | none => rw [hd] at h; cases h
    | some p =>
      rcases p with ⟨len, dataPos⟩; rw [hd] at h; dsimp only at h
      peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexLen⟩
      have hutfEq := toUTF8_of_fromUTF8? (by assumption)
      have hbd : dataPos + len.toNat ≤ bs.size := by assumption
      have hsz : ∀ {s' : String}, s'.toUTF8 = bs.extract dataPos (dataPos + len.toNat) →
          s'.toUTF8.size = len.toNat := fun he => by rw [he, ByteArray.size_extract]; omega
      have hsz' := hsz hutfEq
      have hs_lt : ∀ {n}, n = len.toNat → n < u64Limit := fun he => he ▸ len.toNat_lt
      have hlen_eq : UInt64.ofNat len.toNat = len := UInt64.ofNat_toNat
      refine ⟨by dsimp only [valKeyB]; exact decide_eq_true (hs_lt hsz'), by omega, hbd, ?_⟩
      rw [ByteArray.extract_eq_extract_append_extract dataPos (by omega) (by omega),
        hexLen, encodeKey, ← hutfEq, hsz', hlen_eq]
  case enum vs =>
    peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rcases encodeUint_of_decodeUintAt (by assumption) with ⟨hlt, hle, hex⟩
    exact ⟨(by assumption), hlt, hle, hex⟩

private theorem asKeyTy?_roundtrip {t : ResolvedTy} {k : KeyTy}
    (hk : t.asKeyTy? = some k) : k.toResolvedTy = t := by
  cases t <;> cases hk <;> rfl

private theorem encode_asKeyTy {k : KeyTy} {v : BareVal} :
    encode k.toResolvedTy v = encodeKey k v := by
  cases k <;> (dsimp only [KeyTy.toResolvedTy, encodeKey]; unfold encode; rfl)

private theorem valWfB_asKeyTy {k : KeyTy} {v : BareVal} :
    valWfB k.toResolvedTy v = valKeyB k v := by
  cases k <;> (dsimp only [KeyTy.toResolvedTy, valKeyB]; unfold valWfB; rfl)

private theorem decodeAt_key_eq (k : KeyTy) (bs : ByteArray) (pos : Nat) :
    decodeAt k.toResolvedTy bs pos = decodeKeyAt k bs pos := by
  cases k <;> (dsimp only [KeyTy.toResolvedTy]; unfold decodeAt; rfl)

private theorem decodeKey_resolved_rt {k : KeyTy} {v : BareVal}
    (hwt : WellTyped k.toResolvedTy v) (bs0 bs1 : ByteArray) :
    decodeAt k.toResolvedTy (bs0 ++ encode k.toResolvedTy v ++ bs1) bs0.size =
      some (v, bs0.size + (encode k.toResolvedTy v).size) := by
  rw [decodeAt_key_eq, encode_asKeyTy]
  exact decodeKeyAt_encodeKey_append (by rw [← valWfB_asKeyTy]; exact hwt) bs0 bs1

private theorem decodeKey_rt_of {t : ResolvedTy} {k : KeyTy} {v : BareVal}
    (hk : t.asKeyTy? = some k) (hwt : WellTyped t v) (bs0 bs1 : ByteArray) :
    decodeAt t (bs0 ++ encode t v ++ bs1) bs0.size =
      some (v, bs0.size + (encode t v).size) := by
  obtain rfl := asKeyTy?_roundtrip hk; exact decodeKey_resolved_rt hwt bs0 bs1

private theorem decodeKey_resolved_canon {k : KeyTy} {bs : ByteArray} {pos endPos : Nat}
    {v : BareVal} (h : decodeAt k.toResolvedTy bs pos = some (v, endPos)) :
    WellTyped k.toResolvedTy v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
      bs.extract pos endPos = encode k.toResolvedTy v := by
  rw [decodeAt_key_eq] at h
  rcases encodeKey_of_decodeKeyAt h with ⟨hk, hlt, hle, hex⟩
  exact ⟨by rw [WellTyped, valWfB_asKeyTy]; exact hk, Nat.le_of_lt hlt, hle,
    hex.trans encode_asKeyTy.symm⟩

private theorem decodeKey_canon_of {t : ResolvedTy} {k : KeyTy} {bs : ByteArray}
    {pos endPos : Nat} {v : BareVal} (hk : t.asKeyTy? = some k)
    (h : decodeAt t bs pos = some (v, endPos)) :
    WellTyped t v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode t v := by
  obtain rfl := asKeyTy?_roundtrip hk; exact decodeKey_resolved_canon h

private theorem minWireBytes_key {k : KeyTy} {v : BareVal} (hwt : WellTyped k.toResolvedTy v) :
    k.toResolvedTy.minWireBytes ≤ (encode k.toResolvedTy v).size := by
  have hk : valKeyB k v = true := by rw [← valWfB_asKeyTy]; exact hwt
  rw [encode_asKeyTy]
  match k with
  | .uint =>
    dsimp only [valKeyB] at hk; split at hk <;> try cases hk
    rename_i x
    dsimp only [KeyTy.toResolvedTy, encodeKey]; unfold ResolvedTy.minWireBytes
    exact (encodeUint_size_bounds x).1
  | .int =>
    dsimp only [valKeyB] at hk; split at hk <;> try cases hk
    rename_i x
    dsimp only [KeyTy.toResolvedTy, encodeKey]; unfold ResolvedTy.minWireBytes
    exact (encodeUint_size_bounds (zigzagEncode x)).1
  | .bool =>
    dsimp only [valKeyB] at hk; split at hk <;> try cases hk
    rename_i b
    dsimp only [KeyTy.toResolvedTy, encodeKey]; unfold ResolvedTy.minWireBytes
    cases b <;> decide
  | .str =>
    dsimp only [valKeyB] at hk; split at hk <;> try cases hk
    rename_i s
    have hb := (encodeUint_size_bounds (UInt64.ofNat s.toUTF8.size)).1
    dsimp only [KeyTy.toResolvedTy, encodeKey]; unfold ResolvedTy.minWireBytes
    rw [ByteArray.size_append]; omega
  | .enum _ =>
    dsimp only [valKeyB] at hk; split at hk <;> try cases hk
    rename_i tag
    dsimp only [KeyTy.toResolvedTy, encodeKey]; unfold ResolvedTy.minWireBytes
    exact (encodeUint_size_bounds tag).1
  | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 =>
    dsimp only [valKeyB] at hk; split at hk <;> try cases hk
    dsimp only [KeyTy.toResolvedTy, encodeKey, encodeU8, encodeU16, encodeU32, encodeU64,
      encodeI8, encodeI16, encodeI32, encodeI64]
    unfold ResolvedTy.minWireBytes; rw [encodeFixedLE_size]; decide

private theorem minWireBytes_key_of {t : ResolvedTy} {k : KeyTy} {v : BareVal}
    (hk : t.asKeyTy? = some k) (hwt : WellTyped t v) : t.minWireBytes ≤ (encode t v).size := by
  obtain rfl := asKeyTy?_roundtrip hk; exact minWireBytes_key hwt

/-! ### Full `ResolvedTy` Lower Bounds, Round-Trip & Canonicality -/

mutual
  /-- Every well-formed, well-typed value meets its static minimum wire byte bound (`<= std3`). -/
  public theorem minWireBytes_le_encode (t : ResolvedTy) (v : BareVal)
      (hwf : t.Wf) (hwt : WellTyped t v) : t.minWireBytes ≤ (encode t v).size := by
    match t with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .bool | .str | .enum _ =>
      exact minWireBytes_key_of rfl hwt
    | .f32 =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      unfold ResolvedTy.minWireBytes encode
      dsimp only [encodeU32]; rw [encodeFixedLE_size]; decide
    | .f64 =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      unfold ResolvedTy.minWireBytes encode
      dsimp only [encodeU64]; rw [encodeFixedLE_size]; decide
    | .data none =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i bs
      have hb := (encodeUint_size_bounds (UInt64.ofNat bs.size)).1
      unfold ResolvedTy.minWireBytes encode; dsimp only; rw [ByteArray.size_append]; omega
    | .data (some n) =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      have hsz : _ = n.toNat := beq_iff_eq.mp hwt
      unfold ResolvedTy.minWireBytes encode; dsimp only; omega
    | .void =>
      unfold ResolvedTy.minWireBytes; exact Nat.zero_le _
    | .optional _ =>
      unfold WellTyped valWfB at hwt
      split at hwt
      · unfold ResolvedTy.minWireBytes encode; dsimp only; decide
      · unfold ResolvedTy.minWireBytes encode; dsimp only
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]
        exact Nat.le_add_right 1 _
      · cases hwt
    | .list _ none =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i xs
      have hb := (encodeUint_size_bounds (UInt64.ofNat xs.length)).1
      unfold ResolvedTy.minWireBytes encode; dsimp only; rw [ByteArray.size_append]; omega
    | .list elem (some n) =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i xs
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [Bool.and_eq_true, beq_iff_eq] at hwt
      have hle := encodeList_size_ge elem xs hwf.1.2 hwt.2
      unfold ResolvedTy.minWireBytes encode; dsimp only; rw [← hwt.1]; exact hle
    | .map _ _ =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i kvs
      have hb := (encodeUint_size_bounds (UInt64.ofNat kvs.length)).1
      unfold ResolvedTy.minWireBytes encode; dsimp only; rw [ByteArray.size_append]; omega
    | .union _ =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i tag _
      have hb := (encodeUint_size_bounds tag).1
      unfold ResolvedTy.minWireBytes encode; dsimp only; rw [ByteArray.size_append]; omega
    | .struct fields =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      unfold ResolvedTy.Wf ResolvedTy.wfB ResolvedTy.wfB.wfStructFieldsB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold ResolvedTy.minWireBytes encode; dsimp only
      exact encodeStruct_size_ge fields _ hwf.2 hwt
  termination_by (sizeOf t, 0)

  private theorem encodeList_size_ge (elem : ResolvedTy) (xs : List BareVal)
      (hwf : elem.Wf) (hl : valWfB.valListB elem xs = true) :
      xs.length * elem.minWireBytes ≤ (encode.encodeList elem xs).size := by
    match xs with
    | [] => simp only [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
    | x :: tl =>
      unfold valWfB.valListB at hl; rw [Bool.and_eq_true] at hl
      have hx := minWireBytes_le_encode elem x hwf hl.1
      have hxs := encodeList_size_ge elem tl hwf hl.2
      unfold encode.encodeList
      simp only [ByteArray.size_append, List.length_cons, Nat.succ_mul]; omega
  termination_by (sizeOf elem, sizeOf xs + 1)

  private theorem encodeStruct_size_ge (fs : List (String × ResolvedTy)) (vs : List BareVal)
      (hwf : ResolvedTy.wfB.wfFieldList fs = true) (hvs : valWfB.valStructB fs vs = true) :
      ResolvedTy.minWireBytes.sumFieldMinBytes fs ≤
        (encode.encodeStruct fs vs).size := by match fs, vs with
    | [], [] =>
      unfold ResolvedTy.minWireBytes.sumFieldMinBytes encode.encodeStruct; exact Nat.zero_le _
    | (_, ft) :: fst, v :: vst =>
      unfold ResolvedTy.wfB.wfFieldList at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold valWfB.valStructB at hvs; rw [Bool.and_eq_true] at hvs
      have hf := minWireBytes_le_encode ft v hwf.1.2 hvs.1
      have hfs := encodeStruct_size_ge fst vst hwf.2 hvs.2
      unfold ResolvedTy.minWireBytes.sumFieldMinBytes encode.encodeStruct
      rw [ByteArray.size_append]; omega
    | [], _ :: _ => unfold valWfB.valStructB at hvs; cases hvs
    | _ :: _, [] => unfold valWfB.valStructB at hvs; cases hvs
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
  | [], _ => by unfold encode.encodeMap; exact Nat.zero_le _
  | (_, _) :: _, hm => by
    unfold valWfB.valMapB at hm; simp only [Bool.and_eq_true] at hm
    have hk := encodeKey_size_pos hm.1.1
    have hrest := map_len_le_encodeMap hm.2
    unfold encode.encodeMap
    simp only [ByteArray.size_append, List.length_cons]
    omega

mutual
  /-- Generalized round-trip theorem for any well-formed `t` and well-typed `v` (`<= std3`). -/
  public theorem decodeAt_encode_append (t : ResolvedTy) (v : BareVal)
      (hwf : t.Wf) (hwt : WellTyped t v) (bs0 bs1 : ByteArray) :
      decodeAt t (bs0 ++ encode t v ++ bs1) bs0.size =
        some (v, bs0.size + (encode t v).size) := by match t with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .bool | .str | .enum _ =>
      exact decodeKey_rt_of rfl hwt bs0 bs1
    | .f32 =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i b
      unfold decodeAt encode; dsimp only
      rw [decodeU32At_encodeU32_append]; rfl
    | .f64 =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i b
      unfold decodeAt encode; dsimp only
      rw [decodeU64At_encodeU64_append]; rfl
    | .data none =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i bs
      have hlt : bs.size < 2 ^ 64 := by simpa [u64Limit] using of_decide_eq_true hwt
      have hlen_nat : (UInt64.ofNat bs.size).toNat = bs.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat bs.size) bs0 (bs ++ bs1)
      have hextr := ba_extract2 bs0 (encodeUint (UInt64.ofNat bs.size)) bs bs1
      have hbd : bs0.size + (encodeUint (UInt64.ofNat bs.size)).size + bs.size ≤
          (bs0 ++ encodeUint (UInt64.ofNat bs.size) ++ (bs ++ bs1)).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeAt encode; dsimp only
      rw [ba_split2, hu]; dsimp only; rw [hlen_nat]
      simp only [hbd, ↓reduceIte, hextr]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .data (some n) =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i bs
      have hsz : bs.size = n.toNat := beq_iff_eq.mp hwt
      have hextr : (bs0 ++ bs ++ bs1).extract bs0.size (bs0.size + n.toNat) = bs :=
        hsz ▸ byteArray_extract_slice bs0 bs bs1
      have hbd : bs0.size + n.toNat ≤ (bs0 ++ bs ++ bs1).size := by
        simp only [ByteArray.size_append, hsz]; omega
      unfold decodeAt encode; dsimp only; simp only [hbd, ↓reduceIte, hextr, hsz]
    | .void =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeAt encode; simp only [hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
    | .optional inner =>
      unfold WellTyped valWfB at hwt
      split at hwt
      · have hlt : bs0.size < (bs0 ++ [0].toByteArray ++ bs1).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hget := ba_getElem_byte 0 bs0 bs1 hlt
        unfold decodeAt encode; dsimp only
        simp only [hlt, ↓reduceDIte, hget, beq_self_eq_true, ↓reduceIte,
          List.size_toByteArray, List.length_singleton]
      · rename_i x
        have hinner_wf : inner.Wf := by
          unfold ResolvedTy.Wf ResolvedTy.wfB at hwf; rw [Bool.and_eq_true] at hwf; exact hwf.2
        have hx_wt : WellTyped inner x := hwt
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
        have henc : encode (.optional inner) (.optional (some x)) =
            [1].toByteArray ++ encode inner x := by
          rw [encode]
        rw [henc, decodeAt]
        simp only [hlt, ↓reduceDIte]
        simp only [hget, beq_false_of_ne (by decide : (1 : UInt8) ≠ 0), Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true, ih, ByteArray.size_append, List.size_toByteArray,
          List.length_singleton, Nat.add_assoc]
      · cases hwt
    | .list elem none =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i xs
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwt
      have helem_ne : elem ≠ .void := fun hz => by subst hz; cases hwf.1.1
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
      unfold decodeAt encode; dsimp only
      rw [ba_split2, hu]; dsimp only; rw [hcnt_nat]
      simp only [hguard, ↓reduceIte, hrec]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .list elem (some n) =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i xs
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      simp only [Bool.and_eq_true, beq_iff_eq] at hwt
      have helem_ne : elem ≠ .void := fun hz => by subst hz; cases hwf.1.1
      have hlen_bd := list_len_le_encodeList hwf.1.2 helem_ne hwt.2
      have hguard : n.toNat ≤ (bs0 ++ encode.encodeList elem xs ++ bs1).size - bs0.size := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeListAt_encode_append elem xs hwf.1.2 hwt.2 bs0 bs1
      unfold decodeAt encode; dsimp only; simp only [hguard, ↓reduceIte]; rw [← hwt.1, hrec]
    | .map key val =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i kvs
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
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
      unfold decodeAt encode; dsimp only
      rw [ba_split2, hu]; dsimp only; rw [hcnt_nat]
      simp only [hguard, ↓reduceIte, hrec]
      simp only [hwt.1.2, ↓reduceIte, ByteArray.size_append, Nat.add_assoc]
    | .union arms =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i tag payload
      unfold ResolvedTy.Wf ResolvedTy.wfB ResolvedTy.wfB.wfUnionArmsB at hwf
      simp only [Bool.and_eq_true] at hwf
      have hu := decodeUintAt_encodeUint_append tag bs0 (encode.encodeUnion tag payload arms ++ bs1)
      have harm := decodeUnionArms_encode_append tag payload arms hwf.2 hwt
        (bs0 ++ encodeUint tag) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint tag)
        (encode.encodeUnion tag payload arms) bs1] at harm
      unfold decodeAt encode; dsimp only
      rw [ba_split2, hu]; dsimp only
      rw [harm]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .struct fields =>
      unfold WellTyped valWfB at hwt; split at hwt <;> try cases hwt
      rename_i vs
      unfold ResolvedTy.Wf ResolvedTy.wfB ResolvedTy.wfB.wfStructFieldsB at hwf
      simp only [Bool.and_eq_true] at hwf
      have hrec := decodeStructFields_encode_append fields vs hwf.2 hwt bs0 bs1
      unfold decodeAt encode; dsimp only; rw [hrec]
  termination_by (sizeOf t, 0)

  private theorem decodeListAt_encode_append (elem : ResolvedTy) (xs : List BareVal)
      (hwf : elem.Wf) (hl : valWfB.valListB elem xs = true) (bs0 bs1 : ByteArray) :
      decodeListAt elem xs.length (bs0 ++ encode.encodeList elem xs ++ bs1) bs0.size =
        some (xs, bs0.size + (encode.encodeList elem xs).size) := by
    match xs with
    | [] =>
      have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeListAt encode.encodeList
      simp only [List.length_nil, hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
    | x :: tl =>
      unfold valWfB.valListB at hl; rw [Bool.and_eq_true] at hl
      have hx := decodeAt_encode_append elem x hwf hl.1 bs0 (encode.encodeList elem tl ++ bs1)
      have hxs := decodeListAt_encode_append elem tl hwf hl.2 (bs0 ++ encode elem x) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encode elem x)
        (encode.encodeList elem tl) bs1] at hxs
      unfold decodeListAt encode.encodeList
      dsimp only [List.length_cons]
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
      have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeMapAt encode.encodeMap
      simp only [List.length_nil, hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
    | (kv, vv) :: rest =>
      unfold valWfB.valMapB at hm; simp only [Bool.and_eq_true] at hm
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
      unfold decodeMapAt encode.encodeMap; dsimp only [List.length_cons]
      rw [hassoc, hk]; dsimp only; rw [hassoc2, hv]; dsimp only; rw [hassoc3, hrest]
      simp only [ByteArray.size_append, Nat.add_assoc]
  termination_by (sizeOf val, sizeOf kvs + 1)

  private theorem decodeUnionArms_encode_append (tag : UInt64) (payload : BareVal)
      (arms : List (UInt64 × ResolvedTy)) (hwf : ResolvedTy.wfB.wfArmList arms = true)
      (hu : valWfB.valUnionB tag payload arms = true) (bs0 bs1 : ByteArray) :
      decodeUnionArms tag arms (bs0 ++ encode.encodeUnion tag payload arms ++ bs1) bs0.size =
        some (.union tag payload, bs0.size + (encode.encodeUnion tag payload arms).size) := by
    match arms with
    | [] => unfold valWfB.valUnionB at hu; cases hu
    | (t, ty) :: rest =>
      unfold ResolvedTy.wfB.wfArmList at hwf; rw [Bool.and_eq_true] at hwf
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
    | [], [] =>
      have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeStructFields encode.encodeStruct
      simp only [hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
    | (_, ft) :: fst, v :: vst =>
      unfold ResolvedTy.wfB.wfFieldList at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold valWfB.valStructB at hvs; rw [Bool.and_eq_true] at hvs
      have hf := decodeAt_encode_append ft v hwf.1.2 hvs.1 bs0 (encode.encodeStruct fst vst ++ bs1)
      have hfs := decodeStructFields_encode_append fst vst hwf.2 hvs.2 (bs0 ++ encode ft v) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encode ft v)
        (encode.encodeStruct fst vst) bs1] at hfs
      unfold decodeStructFields encode.encodeStruct
      rw [ba_split2, hf]; dsimp only; rw [hfs]; simp only [ByteArray.size_append, Nat.add_assoc]
    | [], _ :: _ => unfold valWfB.valStructB at hvs; cases hvs
    | _ :: _, [] => unfold valWfB.valStructB at hvs; cases hvs
  termination_by (sizeOf fs, 0)
end

/-- Standalone wire round-trip: decoding `encode t v` at offset `0` recovers `(v, size)`. -/
public theorem decode_encode {t : ResolvedTy} {v : BareVal} (hwf : t.Wf) (hwt : WellTyped t v) :
    decodeAt t (encode t v) 0 = some (v, (encode t v).size) := by
  simpa using decodeAt_encode_append t v hwf hwt ByteArray.empty ByteArray.empty

/-- Whole-buffer round-trip: `decodeExact t (encode t v) = some v` (`<= std3`). -/
public theorem decodeExact_encode {t : ResolvedTy} {v : BareVal} (hwf : t.Wf)
    (hwt : WellTyped t v) :
    decodeExact t (encode t v) = some v := by
  unfold decodeExact; rw [decode_encode hwf hwt]; simp

mutual
  /-- Complete canonicality of `decodeAt`: accepted wire slices imply `WellTyped` and
  re-encode identically to `bs.extract pos endPos` (`<= std3`). -/
  public theorem encode_of_decodeAt (t : ResolvedTy) (bs : ByteArray) (pos endPos : Nat)
      (v : BareVal) (hwf : t.Wf) (h : decodeAt t bs pos = some (v, endPos)) :
      WellTyped t v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode t v := by
    match t with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .bool | .str | .enum _ =>
      exact decodeKey_canon_of rfl h
    | .f32 =>
      unfold decodeAt at h; dsimp only at h
      rcases wrap_canon (fun hd => by
        rcases encodeU32_of_decodeU32At hd with ⟨rfl, h2, hex⟩; exact ⟨by omega, h2, hex⟩) h with
        ⟨x, rfl, h1, h2, hex⟩
      exact ⟨by unfold WellTyped valWfB; rfl, Nat.le_of_lt h1, h2,
        by unfold encode; exact hex⟩
    | .f64 =>
      unfold decodeAt at h; dsimp only at h
      rcases wrap_canon (fun hd => by
        rcases encodeU64_of_decodeU64At hd with ⟨rfl, h2, hex⟩; exact ⟨by omega, h2, hex⟩) h with
        ⟨x, rfl, h1, h2, hex⟩
      exact ⟨by unfold WellTyped valWfB; rfl, Nat.le_of_lt h1, h2,
        by unfold encode; exact hex⟩
    | .data none =>
      unfold decodeAt at h
      cases hd : decodeUintAt bs pos with
      | none => rw [hd] at h; cases h
      | some p =>
        rcases p with ⟨len, dataPos⟩; rw [hd] at h; dsimp only at h
        peel_opt h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexLen⟩
        have hbd : dataPos + len.toNat ≤ bs.size := by assumption
        have hsz : (bs.extract dataPos (dataPos + len.toNat)).size = len.toNat := by
          simp [ByteArray.size_extract]; omega
        have hlt64 : (bs.extract dataPos (dataPos + len.toNat)).size < u64Limit := by
          rw [hsz]; exact len.toNat_lt
        have hlen_eq : UInt64.ofNat (bs.extract dataPos (dataPos + len.toNat)).size = len := by
          rw [hsz]; exact UInt64.ofNat_toNat
        refine ⟨by unfold WellTyped valWfB; exact decide_eq_true hlt64, by omega, hbd, ?_⟩
        unfold encode; dsimp only
        rw [ByteArray.extract_eq_extract_append_extract dataPos (by omega) (by omega),
          hexLen, hlen_eq]
    | .data (some n) =>
      unfold decodeAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hbd : pos + n.toNat ≤ bs.size := by assumption
      have hsz : (bs.extract pos (pos + n.toNat)).size = n.toNat := by
        simp [ByteArray.size_extract]; omega
      exact ⟨by unfold WellTyped valWfB; exact beq_iff_eq.mpr hsz, by omega, hbd,
        by unfold encode; rfl⟩
    | .void =>
      unfold decodeAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by unfold WellTyped valWfB; rfl, Nat.le_refl pos, (by assumption),
        by unfold encode; simp⟩
    | .optional inner =>
      have hinner_wf : inner.Wf := by
        unfold ResolvedTy.Wf ResolvedTy.wfB at hwf; rw [Bool.and_eq_true] at hwf; exact hwf.2
      unfold decodeAt at h; by_cases hpos : pos < bs.size
      · simp only [hpos, ↓reduceDIte] at h; by_cases h0 : bs[pos] = 0
        · simp only [beq_iff_eq.mpr h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by unfold WellTyped valWfB; rfl, Nat.le_succ pos, hpos, ?_⟩
          rw [ByteArray.extract_add_one hpos, h0]; unfold encode; rfl
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h1 : bs[pos] = 1
          · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at h; peel_opt h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases encode_of_decodeAt inner bs (pos + 1) _ _ hinner_wf (by assumption) with
              ⟨hxwt, hle1, hle2, hex⟩
            refine ⟨by unfold WellTyped valWfB; exact hxwt, by omega, hle2, ?_⟩
            rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (by omega) hle1,
              ByteArray.extract_add_one hpos, h1, hex]
            rw [encode]
          · simp [beq_false_of_ne h1] at h
      · simp [hpos] at h
    | .list elem none =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeAt at h
      cases hd : decodeUintAt bs pos with
      | none => rw [hd] at h; cases h
      | some p =>
        rcases p with ⟨cnt, itemsPos⟩; rw [hd] at h; dsimp only at h; peel_opt h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexCnt⟩
        rcases encode_of_decodeListAt elem bs cnt.toNat itemsPos _ _ hwf.1.2 (by assumption) with
          ⟨hxs_len, hxs_wt, hpos1, hle1, hexList⟩
        have hlt64 : ∀ xs : List BareVal, xs.length = cnt.toNat → xs.length < u64Limit :=
          fun _ h => h ▸ cnt.toNat_lt
        have hcnt_eq : ∀ xs : List BareVal, xs.length = cnt.toNat →
            UInt64.ofNat xs.length = cnt := fun _ h => h ▸ UInt64.ofNat_toNat
        refine ⟨by
          unfold WellTyped valWfB; dsimp only
          rw [Bool.and_eq_true]; exact ⟨decide_eq_true (hlt64 _ hxs_len), hxs_wt⟩,
          by omega, hle1, ?_⟩
        unfold encode; dsimp only
        rw [ByteArray.extract_eq_extract_append_extract itemsPos (by omega) hpos1,
          hexCnt, hexList, ← hcnt_eq _ hxs_len]
    | .list elem (some n) =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeListAt elem bs n.toNat pos _ _ hwf.1.2 (by assumption) with
        ⟨hxs_len, hxs_wt, hpos1, hle1, hexList⟩
      exact ⟨by
        unfold WellTyped valWfB; dsimp only
        rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr hxs_len, hxs_wt⟩,
        hpos1, hle1, by unfold encode; exact hexList⟩
    | .map key val =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold decodeAt at h
      cases hd : decodeUintAt bs pos with
      | none => rw [hd] at h; cases h
      | some p =>
        rcases p with ⟨cnt, itemsPos⟩; rw [hd] at h; dsimp only at h; peel_opt h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexCnt⟩
        rcases encode_of_decodeMapAt key val bs cnt.toNat itemsPos _ _ hwf.2 (by assumption) with
          ⟨hkvs_len, hkvs_wt, hpos1, hle1, hexMap⟩
        have hlt64 : ∀ kvs : List (BareVal × BareVal), kvs.length = cnt.toNat →
            kvs.length < u64Limit := fun _ h => h ▸ cnt.toNat_lt
        have hcnt_eq : ∀ kvs : List (BareVal × BareVal), kvs.length = cnt.toNat →
            UInt64.ofNat kvs.length = cnt := fun _ h => h ▸ UInt64.ofNat_toNat
        refine ⟨by
          unfold WellTyped valWfB; dsimp only
          simp only [Bool.and_eq_true]
          exact ⟨⟨decide_eq_true (hlt64 _ hkvs_len), (by assumption : hasNoDupsB _ = true)⟩,
            hkvs_wt⟩,
          by omega, hle1, ?_⟩
        unfold encode; dsimp only
        rw [ByteArray.extract_eq_extract_append_extract itemsPos (by omega) hpos1,
          hexCnt, hexMap, ← hcnt_eq _ hkvs_len]
    | .union arms =>
      unfold ResolvedTy.Wf ResolvedTy.wfB ResolvedTy.wfB.wfUnionArmsB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold decodeAt at h
      cases hd : decodeUintAt bs pos with
      | none => rw [hd] at h; cases h
      | some p =>
        rcases p with ⟨tag, armPos⟩; rw [hd] at h; dsimp only at h
        rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexTag⟩
        rcases encode_of_decodeUnionArms tag arms bs armPos endPos v hwf.2 h with
          ⟨payload, rfl, hwtU, hpos1, hle1, hexArm⟩
        refine ⟨by unfold WellTyped valWfB; exact hwtU, by omega, hle1, ?_⟩
        unfold encode; dsimp only
        rw [ByteArray.extract_eq_extract_append_extract armPos (by omega) hpos1, hexTag, hexArm]
    | .struct fields =>
      unfold ResolvedTy.Wf ResolvedTy.wfB ResolvedTy.wfB.wfStructFieldsB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold decodeAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeStructFields fields bs pos _ _ hwf.2 (by assumption) with
        ⟨hwtS, h1, h2, hexS⟩
      exact ⟨by unfold WellTyped valWfB; exact hwtS, h1, h2, by unfold encode; exact hexS⟩
  termination_by (sizeOf t, 0)

  private theorem encode_of_decodeListAt (elem : ResolvedTy) (bs : ByteArray)
      (n pos endPos : Nat) (xs : List BareVal) (hwf : elem.Wf)
      (h : decodeListAt elem n bs pos = some (xs, endPos)) :
      xs.length = n ∧ valWfB.valListB elem xs = true ∧
        pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode.encodeList elem xs := by
    match n with
    | 0 =>
      unfold decodeListAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, by unfold valWfB.valListB; rfl, Nat.le_refl pos, (by assumption),
        by unfold encode.encodeList; simp⟩
    | k + 1 =>
      unfold decodeListAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeAt elem bs pos _ _ hwf (by assumption) with ⟨hxwt, h1, _, hexX⟩
      rcases encode_of_decodeListAt elem bs k _ _ _ hwf (by assumption) with
        ⟨hlen, htwt, h2, hle, hexT⟩
      unfold WellTyped at hxwt
      refine ⟨by simp [hlen],
        by unfold valWfB.valListB; rw [hxwt, htwt]; rfl, by omega, hle, ?_⟩
      rw [ByteArray.extract_eq_extract_append_extract _ h1 h2, hexX, hexT]
      rw [encode.encodeList]
  termination_by (sizeOf elem, n + 1)

  private theorem encode_of_decodeMapAt (key : KeyTy) (val : ResolvedTy) (bs : ByteArray)
      (n pos endPos : Nat) (kvs : List (BareVal × BareVal)) (hwf : val.Wf)
      (h : decodeMapAt key val n bs pos = some (kvs, endPos)) :
      kvs.length = n ∧ valWfB.valMapB key val kvs = true ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeMap key val kvs := by match n with
    | 0 =>
      unfold decodeMapAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, by unfold valWfB.valMapB; rfl, Nat.le_refl pos, (by assumption),
        by unfold encode.encodeMap; simp⟩
    | k + 1 =>
      unfold decodeMapAt at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encodeKey_of_decodeKeyAt (by assumption) with ⟨hkwt, hlt1, _, hexK⟩
      rcases encode_of_decodeAt val bs _ _ _ hwf (by assumption) with ⟨hvwt, h2, _, hexV⟩
      rcases encode_of_decodeMapAt key val bs k _ _ _ hwf (by assumption) with
        ⟨hlen, hrwt, h3, hle, hexR⟩
      unfold WellTyped at hvwt
      refine ⟨by simp [hlen],
        by unfold valWfB.valMapB; rw [hkwt, hvwt, hrwt]; rfl, by omega, hle, ?_⟩
      rw [ByteArray.extract_eq_extract_append_extract _ (by omega) h3,
        ByteArray.extract_eq_extract_append_extract _ (by omega) h2, hexK, hexV, hexR]
      rw [encode.encodeMap]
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
      unfold ResolvedTy.wfB.wfArmList at hwf; rw [Bool.and_eq_true] at hwf
      unfold decodeUnionArms at h; by_cases hteq : t = tag
      · have hbeq : (t == tag) = true := beq_iff_eq.mpr hteq
        simp only [hbeq, ↓reduceIte] at h; peel_opt h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        rcases encode_of_decodeAt ty bs pos _ _ hwf.1 (by assumption) with ⟨hwt, hpos1, hle, hex⟩
        unfold WellTyped at hwt
        exact ⟨_, rfl,
          by unfold valWfB.valUnionB; simp only [hbeq, ↓reduceIte]; exact hwt,
          hpos1, hle,
          by unfold encode.encodeUnion; simp only [hbeq, ↓reduceIte]; exact hex⟩
      · have hbeq : (t == tag) = false := beq_false_of_ne hteq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
        rcases encode_of_decodeUnionArms tag rest bs pos endPos v hwf.2 h with
          ⟨payload, rfl, hwtR, hpos1, hle, hexR⟩
        exact ⟨payload, rfl,
          by unfold valWfB.valUnionB; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact hwtR,
          hpos1, hle,
          by
            unfold encode.encodeUnion
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact hexR⟩
  termination_by (sizeOf arms, 0)

  private theorem encode_of_decodeStructFields (fs : List (String × ResolvedTy))
      (bs : ByteArray) (pos endPos : Nat) (vs : List BareVal)
      (hwf : ResolvedTy.wfB.wfFieldList fs = true)
      (h : decodeStructFields fs bs pos = some (vs, endPos)) :
      valWfB.valStructB fs vs = true ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeStruct fs vs := by match fs with
    | [] =>
      unfold decodeStructFields at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by unfold valWfB.valStructB; rfl, Nat.le_refl pos, (by assumption),
        by unfold encode.encodeStruct; simp⟩
    | (_, ft) :: rest =>
      unfold ResolvedTy.wfB.wfFieldList at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeStructFields at h; peel_opt h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeAt ft bs pos _ _ hwf.1.2 (by assumption) with ⟨hwt1, h1, _, hex1⟩
      rcases encode_of_decodeStructFields rest bs _ _ _ hwf.2 (by assumption) with
        ⟨hwtR, h2, hle, hexR⟩
      unfold WellTyped at hwt1
      refine ⟨by unfold valWfB.valStructB; rw [hwt1, hwtR]; rfl, by omega, hle, ?_⟩
      rw [ByteArray.extract_eq_extract_append_extract _ h1 h2, hex1, hexR]
      rw [encode.encodeStruct]
  termination_by (sizeOf fs, 0)
end

/-- Injectivity of `encode` on well-typed values (`decode_encode_inj`, `<= std3`). -/
public theorem decode_encode_inj {t : ResolvedTy} {v1 v2 : BareVal}
    (hwf : t.Wf) (h1 : WellTyped t v1) (h2 : WellTyped t v2)
    (heq : encode t v1 = encode t v2) : v1 = v2 := by
  have hd1 := decode_encode hwf h1; have hd2 := decode_encode hwf h2
  rw [heq, hd2] at hd1; simp only [Option.some.injEq, Prod.mk.injEq] at hd1; exact hd1.1.symm

/-- Whole-buffer canonicality: `decodeExact t bs = some v` forces `WellTyped t v` and
`encode t v = bs` (`<= std3`). -/
public theorem encode_of_decodeExact {t : ResolvedTy} {bs : ByteArray} {v : BareVal}
    (hwf : t.Wf) (h : decodeExact t bs = some v) : WellTyped t v ∧ encode t v = bs := by
  unfold decodeExact at h; peel_opt h
  have heq : _ = bs.size := beq_iff_eq.mp (by assumption)
  rcases encode_of_decodeAt t bs 0 _ _ hwf (by assumption) with ⟨hwt, _, _, hex⟩
  simp only [Option.some.injEq] at h; subst h
  rw [heq] at hex; exact ⟨hwt, by simpa using hex.symm⟩

/-- Exact bidirectional soundness + completeness + canonicality of `decodeExact` (`<= std3`). -/
public theorem decodeExact_encode_iff {t : ResolvedTy} {bs : ByteArray} {v : BareVal} (hwf : t.Wf) :
    decodeExact t bs = some v ↔ WellTyped t v ∧ encode t v = bs :=
  ⟨encode_of_decodeExact hwf, fun ⟨hwt, heq⟩ => heq ▸ decodeExact_encode hwf hwt⟩

end LeanQbe.T.Frontend.Bare
