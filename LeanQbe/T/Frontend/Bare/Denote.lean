/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Wf
public import LeanQbe.T.Frontend.Bare.Utf8
public import LeanQbe.T.Frontend.Bare.Varint
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe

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

mutual
  private def beqBareValCore (a b : BareVal) : Bool :=
    match a with
    | .uint x => if h : b.ctorIdx = 0 then BareVal.uint.elim b h (fun y => x == y) else false
    | .int x => if h : b.ctorIdx = 1 then BareVal.int.elim b h (fun y => x == y) else false
    | .u8 x => if h : b.ctorIdx = 2 then BareVal.u8.elim b h (fun y => x == y) else false
    | .u16 x => if h : b.ctorIdx = 3 then BareVal.u16.elim b h (fun y => x == y) else false
    | .u32 x => if h : b.ctorIdx = 4 then BareVal.u32.elim b h (fun y => x == y) else false
    | .u64 x => if h : b.ctorIdx = 5 then BareVal.u64.elim b h (fun y => x == y) else false
    | .i8 x => if h : b.ctorIdx = 6 then BareVal.i8.elim b h (fun y => x == y) else false
    | .i16 x => if h : b.ctorIdx = 7 then BareVal.i16.elim b h (fun y => x == y) else false
    | .i32 x => if h : b.ctorIdx = 8 then BareVal.i32.elim b h (fun y => x == y) else false
    | .i64 x => if h : b.ctorIdx = 9 then BareVal.i64.elim b h (fun y => x == y) else false
    | .f32 x => if h : b.ctorIdx = 10 then BareVal.f32.elim b h (fun y => x == y) else false
    | .f64 x => if h : b.ctorIdx = 11 then BareVal.f64.elim b h (fun y => x == y) else false
    | .bool x => if h : b.ctorIdx = 12 then BareVal.bool.elim b h (fun y => x == y) else false
    | .str x => if h : b.ctorIdx = 13 then BareVal.str.elim b h (fun y => x == y) else false
    | .data x =>
      if h : b.ctorIdx = 14 then
        BareVal.data.elim b h (fun y => x.data.toList == y.data.toList)
      else false
    | .void => decide (b.ctorIdx = 15)
    | .enum x => if h : b.ctorIdx = 16 then BareVal.enum.elim b h (fun y => x == y) else false
    | .optional x =>
      if h : b.ctorIdx = 17 then BareVal.optional.elim b h (fun y => beqOptCore x y) else false
    | .list x =>
      if h : b.ctorIdx = 18 then BareVal.list.elim b h (fun y => beqListCore x y) else false
    | .map x =>
      if h : b.ctorIdx = 19 then BareVal.map.elim b h (fun y => beqPairsCore x y) else false
    | .union ta pa =>
      if h : b.ctorIdx = 20 then
        BareVal.union.elim b h (fun tb pb => ta == tb && beqBareValCore pa pb)
      else false
    | .struct x =>
      if h : b.ctorIdx = 21 then BareVal.struct.elim b h (fun y => beqListCore x y) else false
  termination_by structural a

  private def beqOptCore : Option BareVal → Option BareVal → Bool
    | none, none => true
    | some a, some b => beqBareValCore a b
    | none, some _ => false
    | some _, none => false
  termination_by structural oa => oa

  private def beqListCore : List BareVal → List BareVal → Bool
    | [], [] => true
    | a :: as, b :: bs => beqBareValCore a b && beqListCore as bs
    | [], _ :: _ => false
    | _ :: _, [] => false
  termination_by structural xs => xs

  private def beqPairsCore : List (BareVal × BareVal) → List (BareVal × BareVal) → Bool
    | [], [] => true
    | (ka, va) :: as, (kb, vb) :: bs =>
      beqBareValCore ka kb && beqBareValCore va vb && beqPairsCore as bs
    | [], _ :: _ => false
    | _ :: _, [] => false
  termination_by structural xs => xs
end

/-- Structural Boolean equality on `BareVal` (including exact `ByteArray` octet comparison). -/
public def beqBareVal (a b : BareVal) : Bool :=
  beqBareValCore a b

public def beqBareVal.beqOpt : Option BareVal → Option BareVal → Bool :=
  beqOptCore

public def beqBareVal.beqList : List BareVal → List BareVal → Bool :=
  beqListCore

public def beqBareVal.beqPairs : List (BareVal × BareVal) → List (BareVal × BareVal) → Bool :=
  beqPairsCore

public instance : BEq BareVal := ⟨beqBareVal⟩

@[expose] public section

/-- Typing predicate for BARE `map` key types (`KeyTy`). -/
def valKeyB (k : KeyTy) (v : BareVal) : Bool :=
  match k with
  | .uint => decide (v.ctorIdx = 0)
  | .int => decide (v.ctorIdx = 1)
  | .u8 => decide (v.ctorIdx = 2)
  | .u16 => decide (v.ctorIdx = 3)
  | .u32 => decide (v.ctorIdx = 4)
  | .u64 => decide (v.ctorIdx = 5)
  | .i8 => decide (v.ctorIdx = 6)
  | .i16 => decide (v.ctorIdx = 7)
  | .i32 => decide (v.ctorIdx = 8)
  | .i64 => decide (v.ctorIdx = 9)
  | .bool => decide (v.ctorIdx = 12)
  | .str =>
    if h : v.ctorIdx = 13 then
      BareVal.str.elim v h (fun s => decide (s.toUTF8.size < u64Limit))
    else false
  | .enum vs =>
    if h : v.ctorIdx = 16 then
      BareVal.enum.elim v h (fun tag => vs.any (fun p => p.2 == tag))
    else false

/-- Structural list-element well-typedness loop parameterized by element checker. -/
def valListLoop (p : BareVal → Bool) : List BareVal → Bool
  | [] => true
  | x :: xs => p x && valListLoop p xs

/-- Structural map-entry well-typedness loop parameterized by value checker. -/
def valMapLoop (key : KeyTy) (p : BareVal → Bool) : List (BareVal × BareVal) → Bool
  | [] => true
  | (k, v) :: rest => valKeyB key k && p v && valMapLoop key p rest

mutual
  /-- Check computable value well-typedness against a `ResolvedTy`. -/
  def valWfB (t : ResolvedTy) (v : BareVal) : Bool :=
    match t with
    | .uint => decide (v.ctorIdx = 0)
    | .int => decide (v.ctorIdx = 1)
    | .u8 => decide (v.ctorIdx = 2)
    | .u16 => decide (v.ctorIdx = 3)
    | .u32 => decide (v.ctorIdx = 4)
    | .u64 => decide (v.ctorIdx = 5)
    | .i8 => decide (v.ctorIdx = 6)
    | .i16 => decide (v.ctorIdx = 7)
    | .i32 => decide (v.ctorIdx = 8)
    | .i64 => decide (v.ctorIdx = 9)
    | .f32 => decide (v.ctorIdx = 10)
    | .f64 => decide (v.ctorIdx = 11)
    | .bool => decide (v.ctorIdx = 12)
    | .str =>
      if h : v.ctorIdx = 13 then
        BareVal.str.elim v h (fun s => decide (s.toUTF8.size < u64Limit))
      else false
    | .data none =>
      if h : v.ctorIdx = 14 then
        BareVal.data.elim v h (fun bs => decide (bs.size < u64Limit))
      else false
    | .data (some n) =>
      if h : v.ctorIdx = 14 then
        BareVal.data.elim v h (fun bs => bs.size == n.toNat)
      else false
    | .void => decide (v.ctorIdx = 15)
    | .enum vs =>
      if h : v.ctorIdx = 16 then
        BareVal.enum.elim v h (fun tag => vs.any (fun p => p.2 == tag))
      else false
    | .optional inner =>
      if h : v.ctorIdx = 17 then
        BareVal.optional.elim v h fun
          | none => true
          | some x => valWfB inner x
      else false
    | .list elem none =>
      if h : v.ctorIdx = 18 then
        BareVal.list.elim v h (fun xs =>
          decide (xs.length < u64Limit) && valListLoop (valWfB elem) xs)
      else false
    | .list elem (some n) =>
      if h : v.ctorIdx = 18 then
        BareVal.list.elim v h (fun xs => (xs.length == n.toNat) && valListLoop (valWfB elem) xs)
      else false
    | .map key val =>
      if h : v.ctorIdx = 19 then
        BareVal.map.elim v h fun kvs =>
          decide (kvs.length < u64Limit) && hasNoDupsB (kvs.map Prod.fst) &&
            valMapLoop key (valWfB val) kvs
      else false
    | .union arms =>
      if h : v.ctorIdx = 20 then
        BareVal.union.elim v h (fun tag payload => valWfB.valUnionB tag payload arms)
      else false
    | .struct fields =>
      if h : v.ctorIdx = 21 then
        BareVal.struct.elim v h (fun vs => valWfB.valStructB fields vs)
      else false
  termination_by structural t

  def valWfB.valUnionB (tag : UInt64) (payload : BareVal) : List (UInt64 × ResolvedTy) → Bool
    | [] => false
    | (t, ty) :: rest =>
      if t == tag then valWfB ty payload else valWfB.valUnionB tag payload rest
  termination_by structural xs => xs

  def valWfB.valStructB : List (String × ResolvedTy) → List BareVal → Bool
    | [], [] => true
    | (_, ft) :: fs, v :: vs => valWfB ft v && valWfB.valStructB fs vs
    | [], _ :: _ => false
    | _ :: _, [] => false
  termination_by structural fs => fs
end

def valWfB.valListB (elem : ResolvedTy) (xs : List BareVal) : Bool :=
  valListLoop (valWfB elem) xs

def valWfB.valMapB (key : KeyTy) (val : ResolvedTy) (kvs : List (BareVal × BareVal)) : Bool :=
  valMapLoop key (valWfB val) kvs

/-- Prop-level typing relation (`WellTyped t v ↔ valWfB t v = true`). -/
def WellTyped (t : ResolvedTy) (v : BareVal) : Prop :=
  valWfB t v = true

/-- Canonical wire encoder for BARE `map` key values. -/
def encodeKey (k : KeyTy) (v : BareVal) : ByteArray :=
  match k with
  | .uint => if h : v.ctorIdx = 0 then BareVal.uint.elim v h encodeUint else ByteArray.empty
  | .int => if h : v.ctorIdx = 1 then BareVal.int.elim v h encodeInt else ByteArray.empty
  | .u8 => if h : v.ctorIdx = 2 then BareVal.u8.elim v h encodeU8 else ByteArray.empty
  | .u16 => if h : v.ctorIdx = 3 then BareVal.u16.elim v h encodeU16 else ByteArray.empty
  | .u32 => if h : v.ctorIdx = 4 then BareVal.u32.elim v h encodeU32 else ByteArray.empty
  | .u64 => if h : v.ctorIdx = 5 then BareVal.u64.elim v h encodeU64 else ByteArray.empty
  | .i8 => if h : v.ctorIdx = 6 then BareVal.i8.elim v h encodeI8 else ByteArray.empty
  | .i16 => if h : v.ctorIdx = 7 then BareVal.i16.elim v h encodeI16 else ByteArray.empty
  | .i32 => if h : v.ctorIdx = 8 then BareVal.i32.elim v h encodeI32 else ByteArray.empty
  | .i64 => if h : v.ctorIdx = 9 then BareVal.i64.elim v h encodeI64 else ByteArray.empty
  | .bool =>
    if h : v.ctorIdx = 12 then
      BareVal.bool.elim v h fun
        | false => [0].toByteArray
        | true => [1].toByteArray
    else ByteArray.empty
  | .str =>
    if h : v.ctorIdx = 13 then
      BareVal.str.elim v h (fun s => encodeUint (UInt64.ofNat s.toUTF8.size) ++ s.toUTF8)
    else ByteArray.empty
  | .enum _ => if h : v.ctorIdx = 16 then BareVal.enum.elim v h encodeUint else ByteArray.empty

/-- Structural list-element wire encoder loop parameterized by element encoder. -/
def encodeListLoop (encElem : BareVal → ByteArray) : List BareVal → ByteArray
  | [] => ByteArray.empty
  | x :: xs => encElem x ++ encodeListLoop encElem xs

/-- Structural map-entry wire encoder loop parameterized by value encoder. -/
def encodeMapLoop (key : KeyTy) (encVal : BareVal → ByteArray) :
    List (BareVal × BareVal) → ByteArray
  | [] => ByteArray.empty
  | (k, v) :: rest => encodeKey key k ++ encVal v ++ encodeMapLoop key encVal rest

mutual
  /-- Canonical wire encoder for BARE values (`draft-devault-bare-15` §3). -/
  def encode (t : ResolvedTy) (v : BareVal) : ByteArray :=
    match t with
    | .uint => encodeKey .uint v
    | .int => encodeKey .int v
    | .u8 => encodeKey .u8 v
    | .u16 => encodeKey .u16 v
    | .u32 => encodeKey .u32 v
    | .u64 => encodeKey .u64 v
    | .i8 => encodeKey .i8 v
    | .i16 => encodeKey .i16 v
    | .i32 => encodeKey .i32 v
    | .i64 => encodeKey .i64 v
    | .f32 => if h : v.ctorIdx = 10 then BareVal.f32.elim v h encodeU32 else ByteArray.empty
    | .f64 => if h : v.ctorIdx = 11 then BareVal.f64.elim v h encodeU64 else ByteArray.empty
    | .bool => encodeKey .bool v
    | .str => encodeKey .str v
    | .data none =>
      if h : v.ctorIdx = 14 then
        BareVal.data.elim v h (fun bs => encodeUint (UInt64.ofNat bs.size) ++ bs)
      else ByteArray.empty
    | .data (some _) => if h : v.ctorIdx = 14 then BareVal.data.elim v h id else ByteArray.empty
    | .void => ByteArray.empty
    | .enum vs => encodeKey (.enum vs) v
    | .optional inner =>
      if h : v.ctorIdx = 17 then
        BareVal.optional.elim v h fun
          | none => [0].toByteArray
          | some x => [1].toByteArray ++ encode inner x
      else ByteArray.empty
    | .list elem none =>
      if h : v.ctorIdx = 18 then
        BareVal.list.elim v h (fun xs =>
          encodeUint (UInt64.ofNat xs.length) ++ encodeListLoop (encode elem) xs)
      else ByteArray.empty
    | .list elem (some _) =>
      if h : v.ctorIdx = 18 then
        BareVal.list.elim v h (encodeListLoop (encode elem))
      else ByteArray.empty
    | .map key val =>
      if h : v.ctorIdx = 19 then
        BareVal.map.elim v h (fun kvs =>
          encodeUint (UInt64.ofNat kvs.length) ++ encodeMapLoop key (encode val) kvs)
      else ByteArray.empty
    | .union arms =>
      if h : v.ctorIdx = 20 then
        BareVal.union.elim v h (fun tag payload =>
          encodeUint tag ++ encode.encodeUnion tag payload arms)
      else ByteArray.empty
    | .struct fields =>
      if h : v.ctorIdx = 21 then
        BareVal.struct.elim v h (encode.encodeStruct fields)
      else ByteArray.empty
  termination_by structural t

  def encode.encodeUnion (tag : UInt64) (payload : BareVal) :
      List (UInt64 × ResolvedTy) → ByteArray
    | [] => ByteArray.empty
    | (t, ty) :: rest =>
      if t == tag then encode ty payload else encode.encodeUnion tag payload rest
  termination_by structural xs => xs

  def encode.encodeStruct : List (String × ResolvedTy) → List BareVal → ByteArray
    | (_, ft) :: fs, v :: vs => encode ft v ++ encode.encodeStruct fs vs
    | [], _ => ByteArray.empty
    | _ :: _, [] => ByteArray.empty
  termination_by structural fs => fs
end

def encode.encodeList (elem : ResolvedTy) (xs : List BareVal) : ByteArray :=
  encodeListLoop (encode elem) xs

def encode.encodeMap (key : KeyTy) (val : ResolvedTy) (kvs : List (BareVal × BareVal)) :
    ByteArray :=
  encodeMapLoop key (encode val) kvs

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

/-- Structural fixed-count list decoder loop parameterized by element decoder. -/
def decodeListLoop (decElem : ByteArray → Nat → Option (BareVal × Nat))
    (n : Nat) (bs : ByteArray) (pos : Nat) : Option (List BareVal × Nat) :=
  match n with
  | 0 => if pos ≤ bs.size then some ([], pos) else none
  | k + 1 =>
    match decElem bs pos with
    | some (x, mid) =>
      match decodeListLoop decElem k bs mid with
      | some (xs, endPos) => some (x :: xs, endPos)
      | none => none
    | none => none

/-- Structural fixed-count map decoder loop parameterized by value decoder. -/
def decodeMapLoop (key : KeyTy) (decVal : ByteArray → Nat → Option (BareVal × Nat))
    (n : Nat) (bs : ByteArray) (pos : Nat) : Option (List (BareVal × BareVal) × Nat) :=
  match n with
  | 0 => if pos ≤ bs.size then some ([], pos) else none
  | k + 1 =>
    match decodeKeyAt key bs pos with
    | some (kv, mid1) =>
      match decVal bs mid1 with
      | some (vv, mid2) =>
        match decodeMapLoop key decVal k bs mid2 with
        | some (rest, endPos) => some ((kv, vv) :: rest, endPos)
        | none => none
      | none => none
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
          match decodeListLoop (decodeAt elem) count.toNat bs itemsPos with
          | some (xs, endPos) => some (.list xs, endPos)
          | none => none
        else none
      | none => none
    | .list elem (some n) =>
      if n.toNat ≤ bs.size - pos then
        match decodeListLoop (decodeAt elem) n.toNat bs pos with
        | some (xs, endPos) => some (.list xs, endPos)
        | none => none
      else none
    | .map key val =>
      match decodeUintAt bs pos with
      | some (count, itemsPos) =>
        if count.toNat ≤ bs.size - itemsPos then
          match decodeMapLoop key (decodeAt val) count.toNat bs itemsPos with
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
  termination_by structural t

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
  termination_by structural arms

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
  termination_by structural fields
end

/-- Decode exactly `n` elements of `elem` starting at `pos`. -/
def decodeListAt (elem : ResolvedTy) (n : Nat) (bs : ByteArray) (pos : Nat) :
    Option (List BareVal × Nat) :=
  decodeListLoop (decodeAt elem) n bs pos

/-- Decode exactly `n` entries `(key, val)` starting at `pos`. -/
def decodeMapAt (key : KeyTy) (val : ResolvedTy) (n : Nat) (bs : ByteArray) (pos : Nat) :
    Option (List (BareVal × BareVal) × Nat) :=
  decodeMapLoop key (decodeAt val) n bs pos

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

private theorem dite_false_eq_true {P : Prop} [Decidable P] {f : P → Bool}
    (h : (if hp : P then f hp else false) = true) : ∃ hp : P, f hp = true := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; exact Bool.noConfusion h

local fc_recipe! eb1 (elimFn b h) :=
  "have _hc := (dite_false_eq_true (by unfold beqBareValCore at $h; exact $h)).1; \
   revert $h; refine $elimFn $b _hc fun _y $h => ?_; \
   obtain ⟨_hc2, $h⟩ := dite_false_eq_true (by unfold beqBareValCore at $h; exact $h); \
   rw [Subsingleton.elim _hc2 rfl] at $h; dsimp only at $h"

mutual
  private theorem bareVal_eq_of_beq_aux (a b : BareVal)
      (h : beqBareValCore a b = true) : a = b := by
    cases a
    case uint => frecipe eb1 BareVal.uint.elim b h; rw [beq_iff_eq.mp h]
    case int => frecipe eb1 BareVal.int.elim b h; rw [beq_iff_eq.mp h]
    case u8 => frecipe eb1 BareVal.u8.elim b h; rw [beq_iff_eq.mp h]
    case u16 => frecipe eb1 BareVal.u16.elim b h; rw [beq_iff_eq.mp h]
    case u32 => frecipe eb1 BareVal.u32.elim b h; rw [beq_iff_eq.mp h]
    case u64 => frecipe eb1 BareVal.u64.elim b h; rw [beq_iff_eq.mp h]
    case i8 => frecipe eb1 BareVal.i8.elim b h; rw [beq_iff_eq.mp h]
    case i16 => frecipe eb1 BareVal.i16.elim b h; rw [beq_iff_eq.mp h]
    case i32 => frecipe eb1 BareVal.i32.elim b h; rw [beq_iff_eq.mp h]
    case i64 => frecipe eb1 BareVal.i64.elim b h; rw [beq_iff_eq.mp h]
    case f32 => frecipe eb1 BareVal.f32.elim b h; rw [beq_iff_eq.mp h]
    case f64 => frecipe eb1 BareVal.f64.elim b h; rw [beq_iff_eq.mp h]
    case bool => frecipe eb1 BareVal.bool.elim b h; rw [beq_iff_eq.mp h]
    case str => frecipe eb1 BareVal.str.elim b h; rw [beq_iff_eq.mp h]
    case data => frecipe eb1 BareVal.data.elim b h; rw [(byteArray_beq_iff _ _).mp h]
    case void => unfold beqBareValCore at h; exact BareVal.void.elim b (of_decide_eq_true h) rfl
    case enum => frecipe eb1 BareVal.enum.elim b h; rw [beq_iff_eq.mp h]
    case optional =>
      frecipe eb1 BareVal.optional.elim b h; exact congrArg BareVal.optional (opt_eq_of_beq _ _ h)
    case list =>
      frecipe eb1 BareVal.list.elim b h; exact congrArg BareVal.list (list_eq_of_beq _ _ h)
    case map =>
      frecipe eb1 BareVal.map.elim b h; exact congrArg BareVal.map (pairs_eq_of_beq _ _ h)
    case union ta pa =>
      have _hc := (dite_false_eq_true (by unfold beqBareValCore at h; exact h)).1
      revert h
      refine BareVal.union.elim b _hc fun tb pb h => ?_
      obtain ⟨_hc2, h⟩ := dite_false_eq_true (by unfold beqBareValCore at h; exact h)
      rw [Subsingleton.elim _hc2 rfl] at h; dsimp only at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, bareVal_eq_of_beq_aux pa pb h.2]
    case struct =>
      frecipe eb1 BareVal.struct.elim b h; exact congrArg BareVal.struct (list_eq_of_beq _ _ h)
  termination_by structural a

  private theorem opt_eq_of_beq (oa ob : Option BareVal) (h : beqOptCore oa ob = true) :
      oa = ob := by
    match oa, ob with
    | none, none => rfl
    | some a, some b =>
      unfold beqOptCore at h; exact congrArg some (bareVal_eq_of_beq_aux a b h)
    | none, some _ | some _, none => unfold beqOptCore at h; exact Bool.noConfusion h
  termination_by structural oa

  private theorem list_eq_of_beq (xs ys : List BareVal) (h : beqListCore xs ys = true) :
      xs = ys := by
    match xs, ys with
    | [], [] => rfl
    | x :: as, y :: bs =>
      unfold beqListCore at h; simp only [Bool.and_eq_true] at h
      rw [bareVal_eq_of_beq_aux x y h.1, list_eq_of_beq as bs h.2]
    | [], _ :: _ | _ :: _, [] => unfold beqListCore at h; exact Bool.noConfusion h
  termination_by structural xs

  private theorem pairs_eq_of_beq (xs ys : List (BareVal × BareVal))
      (h : beqPairsCore xs ys = true) : xs = ys := by
    match xs, ys with
    | [], [] => rfl
    | (ka, va) :: as, (kb, vb) :: bs =>
      unfold beqPairsCore at h; simp only [Bool.and_eq_true] at h
      rw [bareVal_eq_of_beq_aux ka kb h.1.1, bareVal_eq_of_beq_aux va vb h.1.2,
        pairs_eq_of_beq as bs h.2]
    | [], _ :: _ | _ :: _, [] => unfold beqPairsCore at h; exact Bool.noConfusion h
  termination_by structural xs
end

public theorem bareVal_eq_of_beq (a b : BareVal) (h : beqBareVal a b = true) : a = b :=
  bareVal_eq_of_beq_aux a b h

mutual
  private theorem beq_of_bareVal_eq_aux (a : BareVal) : beqBareValCore a a = true := by match a with
    | .uint _ | .int _ | .u8 _ | .u16 _ | .u32 _ | .u64 _
    | .i8 _ | .i16 _ | .i32 _ | .i64 _ | .f32 _ | .f64 _
    | .bool _ | .str _ | .enum _ =>
      unfold beqBareValCore; dsimp only; exact beq_self_eq_true _
    | .void => unfold beqBareValCore; rfl
    | .data d => unfold beqBareValCore; dsimp only; exact (byteArray_beq_iff d d).mpr rfl
    | .optional none => unfold beqBareValCore beqOptCore; rfl
    | .optional (some x) =>
      unfold beqBareValCore beqOptCore; dsimp only; exact beq_of_bareVal_eq_aux x
    | .list xs => unfold beqBareValCore; dsimp only; exact list_beq_refl xs
    | .map kvs => unfold beqBareValCore; dsimp only; exact pairs_beq_refl kvs
    | .union _ p =>
      unfold beqBareValCore; dsimp only; rw [beq_self_eq_true, Bool.true_and]
      exact beq_of_bareVal_eq_aux p
    | .struct xs => unfold beqBareValCore; dsimp only; exact list_beq_refl xs
  termination_by structural a

  private theorem list_beq_refl (xs : List BareVal) :
      beqListCore xs xs = true := by match xs with
    | [] => unfold beqListCore; rfl
    | x :: tl =>
      unfold beqListCore; rw [Bool.and_eq_true]
      exact ⟨beq_of_bareVal_eq_aux x, list_beq_refl tl⟩
  termination_by structural xs

  private theorem pairs_beq_refl (kvs : List (BareVal × BareVal)) :
      beqPairsCore kvs kvs = true := by match kvs with
    | [] => unfold beqPairsCore; rfl
    | (k, v) :: tl =>
      unfold beqPairsCore; simp only [Bool.and_eq_true]
      exact ⟨⟨beq_of_bareVal_eq_aux k, beq_of_bareVal_eq_aux v⟩, pairs_beq_refl tl⟩
  termination_by structural kvs
end

public theorem beq_of_bareVal_eq (a : BareVal) : beqBareVal a a = true :=
  beq_of_bareVal_eq_aux a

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

private theorem none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False :=
  nomatch h

private theorem wrap_canon {α : Type} {dec : ByteArray → Nat → Option (α × Nat)}
    {wrap : α → BareVal} {enc : α → ByteArray} {bs : ByteArray} {pos endPos : Nat} {v : BareVal}
    (hcanon : ∀ {x e}, dec bs pos = some (x, e) →
      pos < e ∧ e ≤ bs.size ∧ bs.extract pos e = enc x)
    (h : (Option.map (fun p => (wrap p.1, p.2)) (dec bs pos)) = some (v, endPos)) :
    ∃ x : α, v = wrap x ∧ pos < endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = enc x := by
  cases hd : dec bs pos with
  | none => rw [hd] at h; exact False.elim (none_ne_some h)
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

private theorem ite_none_some {α : Type} {c : Prop} [Decidable c] {t : Option α} {y : α}
    (h : (if c then t else none) = some y) : c ∧ t = some y := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact False.elim (none_ne_some h)

private theorem eq_some_of_ne_none {α : Type} {o : Option α} (h : o ≠ none) :
    ∃ x, o = some x := by
  cases o with
  | none => exact False.elim (h rfl)
  | some x => exact ⟨x, rfl⟩

local fc_recipe! peelSome (e pat h hd) :=
  "obtain ⟨$pat, $hd⟩ : ∃ p, ($e) = some p := \
     (eq_some_of_ne_none fun _h0 => by rw [_h0] at $h; exact none_ne_some $h); \
   rw [$hd] at $h; try dsimp only at $h"

private theorem dite_rfl_true {n : Nat} {f : n = n → Bool} (h : f rfl = true) :
    (if hp : n = n then f hp else false) = true :=
  (dite_eq_left rfl).trans h

local fc_recipe! elimWf1 (elimFn v h) :=
  "obtain ⟨_hc0, $h⟩ := dite_false_eq_true $h; have _hc1 := _hc0; revert _hc0 $h; \
   refine $elimFn $v _hc1 fun _x _hc2 $h => ?_; \
   rw [Subsingleton.elim _hc2 rfl] at $h; dsimp only at $h"

private theorem valKeyB_cases {k : KeyTy} {v : BareVal} (h : valKeyB k v = true) :
    match k with
    | .uint => ∃ x, v = .uint x
    | .int => ∃ x, v = .int x
    | .u8 => ∃ x, v = .u8 x
    | .u16 => ∃ x, v = .u16 x
    | .u32 => ∃ x, v = .u32 x
    | .u64 => ∃ x, v = .u64 x
    | .i8 => ∃ x, v = .i8 x
    | .i16 => ∃ x, v = .i16 x
    | .i32 => ∃ x, v = .i32 x
    | .i64 => ∃ x, v = .i64 x
    | .bool => ∃ x, v = .bool x
    | .str => ∃ s, v = .str s ∧ s.toUTF8.size < u64Limit
    | .enum vs => ∃ tag, v = .enum tag ∧ (vs.any fun p => p.2 == tag) = true := by
  cases k <;> dsimp only [valKeyB] at h ⊢
  case uint => exact BareVal.uint.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case int => exact BareVal.int.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case u8 => exact BareVal.u8.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case u16 => exact BareVal.u16.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case u32 => exact BareVal.u32.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case u64 => exact BareVal.u64.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case i8 => exact BareVal.i8.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case i16 => exact BareVal.i16.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case i32 => exact BareVal.i32.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case i64 => exact BareVal.i64.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case bool => exact BareVal.bool.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case str => frecipe elimWf1 BareVal.str.elim v h; exact ⟨_, rfl, of_decide_eq_true h⟩
  case enum => frecipe elimWf1 BareVal.enum.elim v h; exact ⟨_, rfl, h⟩

/-- Well-typed key encoding is strictly nonempty (`≥ 1` octet). -/
public theorem encodeKey_size_pos {k : KeyTy} {v : BareVal} (h : valKeyB k v = true) :
    1 ≤ (encodeKey k v).size := by
  have hk := valKeyB_cases h
  cases k <;> dsimp only at hk
  case uint => rcases hk with ⟨x, rfl⟩; exact (encodeUint_size_bounds x).1
  case int => rcases hk with ⟨x, rfl⟩; exact (encodeUint_size_bounds (zigzagEncode x)).1
  case bool => rcases hk with ⟨b, rfl⟩; cases b <;> decide
  case str =>
    rcases hk with ⟨s, rfl, _⟩
    have hb := (encodeUint_size_bounds (UInt64.ofNat s.toUTF8.size)).1
    dsimp only [encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [ByteArray.size_append]; omega
  case enum => rcases hk with ⟨tag, rfl, _⟩; exact (encodeUint_size_bounds tag).1
  all_goals
    rcases hk with ⟨_, rfl⟩
    dsimp only [encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    dsimp only [encodeU8, encodeU16, encodeU32, encodeU64,
      encodeI8, encodeI16, encodeI32, encodeI64]
    rw [encodeFixedLE_size]; decide

local fc_recipe! rtFixed (thm) :=
  "dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]; rw [$thm]; \
   dsimp only [Option.map, encodeU8, encodeU16, encodeU32, encodeU64, encodeI8, encodeI16, \
     encodeI32, encodeI64]; rw [encodeFixedLE_size]"

/-- Round-trip of key decoding right after arbitrary prefix `bs0` and suffix `bs1`. -/
public theorem decodeKeyAt_encodeKey_append {k : KeyTy} {v : BareVal} (hv : valKeyB k v = true)
    (bs0 bs1 : ByteArray) :
    decodeKeyAt k (bs0 ++ encodeKey k v ++ bs1) bs0.size =
      some (v, bs0.size + (encodeKey k v).size) := by
  have hk := valKeyB_cases hv
  cases k <;> dsimp only at hk
  case uint =>
    rcases hk with ⟨_, rfl⟩
    dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [decodeUintAt_encodeUint_append]; rfl
  case int =>
    rcases hk with ⟨_, rfl⟩
    dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [decodeIntAt_encodeInt_append]; rfl
  case u8 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeU8At_encodeU8_append
  case u16 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeU16At_encodeU16_append
  case u32 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeU32At_encodeU32_append
  case u64 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeU64At_encodeU64_append
  case i8 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeI8At_encodeI8_append
  case i16 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeI16At_encodeI16_append
  case i32 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeI32At_encodeI32_append
  case i64 => rcases hk with ⟨_, rfl⟩; frecipe rtFixed decodeI64At_encodeI64_append
  case bool =>
    rcases hk with ⟨b, rfl⟩
    cases b
    · have hlt : bs0.size < (bs0 ++ [0].toByteArray ++ bs1).size := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
      have hget := ba_getElem_byte 0 bs0 bs1 hlt
      dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
      simp only [hlt, ↓reduceDIte, hget, beq_self_eq_true, ↓reduceIte,
        List.size_toByteArray, List.length_singleton]
    · have hlt : bs0.size < (bs0 ++ [1].toByteArray ++ bs1).size := by
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
      have hget := ba_getElem_byte 1 bs0 bs1 hlt
      dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
      simp only [hlt, ↓reduceDIte, hget, beq_false_of_ne (by decide : (1 : UInt8) ≠ 0),
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
        List.size_toByteArray, List.length_singleton]
  case str =>
    rcases hk with ⟨s, rfl, hs⟩
    have hs_lt : s.toUTF8.size < 2 ^ 64 := by simpa [u64Limit] using hs
    have hlen_nat : (UInt64.ofNat s.toUTF8.size).toNat = s.toUTF8.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hs_lt]
    have hu := decodeUintAt_encodeUint_append (UInt64.ofNat s.toUTF8.size) bs0 (s.toUTF8 ++ bs1)
    have hextr := ba_extract2 bs0 (encodeUint (UInt64.ofNat s.toUTF8.size)) s.toUTF8 bs1
    have hbd : bs0.size + (encodeUint (UInt64.ofNat s.toUTF8.size)).size + s.toUTF8.size ≤
        (bs0 ++ encodeUint (UInt64.ofNat s.toUTF8.size) ++ (s.toUTF8 ++ bs1)).size := by
      simp only [ByteArray.size_append]; omega
    dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [ba_split2, hu]; dsimp only; rw [hlen_nat]
    simp only [hbd, ↓reduceIte, hextr, fromUTF8?_toUTF8]
    simp only [ByteArray.size_append, Nat.add_assoc]
  case enum =>
    rcases hk with ⟨tag, rfl, htag⟩
    dsimp only [decodeKeyAt, encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [decodeUintAt_encodeUint_append tag bs0 bs1]; dsimp only; rw [ite_eq_left htag]

local fc_recipe! canonFixed (thm h) :=
  "rcases wrap_canon_fixed (by decide) $thm $h with ⟨_, hvEq, h1, h2, hex⟩; \
   subst hvEq; exact ⟨rfl, h1, h2, hex⟩"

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
  case u8 => frecipe canonFixed encodeU8_of_decodeU8At h
  case u16 => frecipe canonFixed encodeU16_of_decodeU16At h
  case u32 => frecipe canonFixed encodeU32_of_decodeU32At h
  case u64 => frecipe canonFixed encodeU64_of_decodeU64At h
  case i8 => frecipe canonFixed encodeI8_of_decodeI8At h
  case i16 => frecipe canonFixed encodeI16_of_decodeI16At h
  case i32 => frecipe canonFixed encodeI32_of_decodeI32At h
  case i64 => frecipe canonFixed encodeI64_of_decodeI64At h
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
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
          exact False.elim (none_ne_some h)
    · simp only [hpos, ↓reduceDIte] at h; exact False.elim (none_ne_some h)
  case str =>
    frecipe peelSome (decodeUintAt bs pos) ⟨len, dataPos⟩ h hd
    obtain ⟨hbd, h⟩ := ite_none_some h
    frecipe peelSome (String.fromUTF8? (bs.extract dataPos (dataPos + len.toNat))) s h hutf
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexLen⟩
    have hutfEq := toUTF8_of_fromUTF8? hutf
    have hsz : ∀ {s' : String}, s'.toUTF8 = bs.extract dataPos (dataPos + len.toNat) →
        s'.toUTF8.size = len.toNat := fun he => by rw [he, ByteArray.size_extract]; omega
    have hsz' := hsz hutfEq
    have hs_lt : ∀ {n}, n = len.toNat → n < u64Limit := fun he => he ▸ len.toNat_lt
    have hlen_eq : UInt64.ofNat len.toNat = len := UInt64.ofNat_toNat
    refine ⟨by dsimp only [valKeyB]; apply dite_rfl_true; exact decide_eq_true (hs_lt hsz'),
      by omega, hbd, ?_⟩
    dsimp only [encodeKey]; simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [ByteArray.extract_eq_extract_append_extract dataPos (by omega) (by omega),
      hexLen, ← hutfEq, hsz', hlen_eq]
  case enum vs =>
    frecipe peelSome (decodeUintAt bs pos) ⟨tag, ep⟩ h hd
    obtain ⟨hany, h⟩ := ite_none_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rcases encodeUint_of_decodeUintAt hd with ⟨hlt, hle, hex⟩
    exact ⟨by dsimp only [valKeyB]; apply dite_rfl_true; exact hany, hlt, hle, hex⟩

private theorem asKeyTy?_roundtrip {t : ResolvedTy} {k : KeyTy}
    (hk : t.asKeyTy? = some k) : k.toResolvedTy = t := by
  cases t <;> cases hk <;> rfl

private theorem encode_asKeyTy {k : KeyTy} {v : BareVal} :
    encode k.toResolvedTy v = encodeKey k v := by
  cases k <;> (rw [encode.eq_def]; rfl)

private theorem valWfB_asKeyTy {k : KeyTy} {v : BareVal} :
    valWfB k.toResolvedTy v = valKeyB k v := by
  cases k <;> (rw [valWfB.eq_def]; rfl)

private theorem decodeAt_key_eq (k : KeyTy) (bs : ByteArray) (pos : Nat) :
    decodeAt k.toResolvedTy bs pos = decodeKeyAt k bs pos := by
  cases k <;> (rw [decodeAt.eq_def]; rfl)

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
  have hk := valKeyB_cases (by rw [← valWfB_asKeyTy]; exact hwt)
  rw [encode_asKeyTy]
  cases k <;> dsimp only at hk
  case uint =>
    rcases hk with ⟨x, rfl⟩
    dsimp only [KeyTy.toResolvedTy, encodeKey, ResolvedTy.minWireBytes]
    exact (encodeUint_size_bounds x).1
  case int =>
    rcases hk with ⟨x, rfl⟩
    dsimp only [KeyTy.toResolvedTy, encodeKey, ResolvedTy.minWireBytes]
    exact (encodeUint_size_bounds (zigzagEncode x)).1
  case bool =>
    rcases hk with ⟨b, rfl⟩
    dsimp only [KeyTy.toResolvedTy, encodeKey, ResolvedTy.minWireBytes]
    cases b <;> decide
  case str =>
    rcases hk with ⟨s, rfl, _⟩
    have hb := (encodeUint_size_bounds (UInt64.ofNat s.toUTF8.size)).1
    dsimp only [KeyTy.toResolvedTy, encodeKey, ResolvedTy.minWireBytes]
    simp only [BareVal.ctorIdx, ↓reduceDIte]
    rw [ByteArray.size_append]; omega
  case enum =>
    rcases hk with ⟨tag, rfl, _⟩
    dsimp only [KeyTy.toResolvedTy, encodeKey, ResolvedTy.minWireBytes]
    exact (encodeUint_size_bounds tag).1
  all_goals
    rcases hk with ⟨_, rfl⟩
    dsimp only [KeyTy.toResolvedTy, encodeKey, ResolvedTy.minWireBytes]
    simp only [BareVal.ctorIdx, ↓reduceDIte]; dsimp only [encodeU8, encodeU16, encodeU32, encodeU64,
      encodeI8, encodeI16, encodeI32, encodeI64]
    rw [encodeFixedLE_size]; decide

private theorem minWireBytes_key_of {t : ResolvedTy} {k : KeyTy} {v : BareVal}
    (hk : t.asKeyTy? = some k) (hwt : WellTyped t v) : t.minWireBytes ≤ (encode t v).size := by
  obtain rfl := asKeyTy?_roundtrip hk; exact minWireBytes_key hwt

private theorem valWfB_cases {t : ResolvedTy} {v : BareVal} (h : WellTyped t v) :
    match t with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .bool | .str | .enum _ => True
    | .f32 => ∃ b, v = .f32 b
    | .f64 => ∃ b, v = .f64 b
    | .data len? =>
      match len? with
      | none => ∃ bs, v = .data bs ∧ bs.size < u64Limit
      | some n => ∃ bs, v = .data bs ∧ bs.size = n.toNat
    | .void => v = .void
    | .optional inner => v = .optional none ∨ ∃ x, v = .optional (some x) ∧ WellTyped inner x
    | .list elem len? =>
      match len? with
      | none => ∃ xs, v = .list xs ∧ xs.length < u64Limit ∧ valWfB.valListB elem xs = true
      | some n => ∃ xs, v = .list xs ∧ xs.length = n.toNat ∧ valWfB.valListB elem xs = true
    | .map key val =>
      ∃ kvs, v = .map kvs ∧ kvs.length < u64Limit ∧ hasNoDupsB (kvs.map Prod.fst) = true ∧
        valWfB.valMapB key val kvs = true
    | .union arms => ∃ tag p, v = .union tag p ∧ valWfB.valUnionB tag p arms = true
    | .struct fields => ∃ vs, v = .struct vs ∧ valWfB.valStructB fields vs = true := by
  dsimp only [WellTyped] at h
  cases t
  case uint | int | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64 | bool | str | enum => trivial
  case f32 =>
    dsimp only; rw [valWfB.eq_def] at h
    exact BareVal.f32.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case f64 =>
    dsimp only; rw [valWfB.eq_def] at h
    exact BareVal.f64.elim v (of_decide_eq_true h) fun x => ⟨x, rfl⟩
  case void =>
    dsimp only; rw [valWfB.eq_def] at h; exact BareVal.void.elim v (of_decide_eq_true h) rfl
  case data len? =>
    cases len? <;> (dsimp only; rw [valWfB.eq_def] at h; dsimp only at h)
    · frecipe elimWf1 BareVal.data.elim v h; exact ⟨_, rfl, of_decide_eq_true h⟩
    · frecipe elimWf1 BareVal.data.elim v h; exact ⟨_, rfl, beq_iff_eq.mp h⟩
  case optional inner =>
    dsimp only; rw [valWfB.eq_def] at h; dsimp only at h
    obtain ⟨_hc0, h⟩ := dite_false_eq_true h
    have _hc1 := _hc0; revert _hc0 h
    refine BareVal.optional.elim v _hc1 fun v? _hc2 h => ?_
    rw [Subsingleton.elim _hc2 rfl] at h; dsimp only at h
    cases v?
    · exact Or.inl rfl
    · exact Or.inr ⟨_, rfl, h⟩
  case list elem len? =>
    cases len? <;> (dsimp only; rw [valWfB.eq_def] at h; dsimp only at h)
    · frecipe elimWf1 BareVal.list.elim v h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨_, rfl, h.1, h.2⟩
    · frecipe elimWf1 BareVal.list.elim v h
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, rfl, h.1, h.2⟩
  case map key val =>
    dsimp only; rw [valWfB.eq_def] at h; dsimp only at h
    frecipe elimWf1 BareVal.map.elim v h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨_, rfl, h.1.1, h.1.2, h.2⟩
  case union arms =>
    dsimp only; rw [valWfB.eq_def] at h; dsimp only at h
    obtain ⟨_hc0, h⟩ := dite_false_eq_true h
    have _hc1 := _hc0; revert _hc0 h
    refine BareVal.union.elim v _hc1 fun tag p _hc2 h => ?_
    rw [Subsingleton.elim _hc2 rfl] at h; exact ⟨tag, p, rfl, h⟩
  case struct fields =>
    dsimp only; rw [valWfB.eq_def] at h; dsimp only at h
    frecipe elimWf1 BareVal.struct.elim v h; exact ⟨_, rfl, h⟩

/-! ### Full `ResolvedTy` Lower Bounds, Round-Trip & Canonicality -/

private theorem encodeList_size_ge_with (elem : ResolvedTy)
    (ihElem : ∀ x, WellTyped elem x → elem.minWireBytes ≤ (encode elem x).size) :
    ∀ (xs : List BareVal), valWfB.valListB elem xs = true →
      xs.length * elem.minWireBytes ≤ (encode.encodeList elem xs).size
  | [], _ => by simp only [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
  | x :: tl, hl => by
    dsimp only [valWfB.valListB, valListLoop] at hl; rw [Bool.and_eq_true] at hl
    have hx := ihElem x hl.1
    have hxs := encodeList_size_ge_with elem ihElem tl hl.2
    dsimp only [encode.encodeList] at hxs
    dsimp only [encode.encodeList, encodeListLoop]
    simp only [ByteArray.size_append, List.length_cons, Nat.succ_mul]; omega

mutual
  private theorem minWireBytes_le_encode_aux (t : ResolvedTy) (v : BareVal)
      (hwf : t.Wf) (hwt : WellTyped t v) : t.minWireBytes ≤ (encode t v).size := by
    have hv := valWfB_cases hwt
    match t with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .bool | .str | .enum _ =>
      exact minWireBytes_key_of rfl hwt
    | .f32 =>
      rcases hv with ⟨_, rfl⟩
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]; dsimp only [encodeU32]
      rw [encodeFixedLE_size]; decide
    | .f64 =>
      rcases hv with ⟨_, rfl⟩
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]; dsimp only [encodeU64]
      rw [encodeFixedLE_size]; decide
    | .data none =>
      rcases hv with ⟨bs, rfl, _⟩
      have hb := (encodeUint_size_bounds (UInt64.ofNat bs.size)).1
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.size_append]; omega
    | .data (some n) =>
      rcases hv with ⟨_, rfl, hsz⟩
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]; dsimp only [id]; omega
    | .void =>
      dsimp only [ResolvedTy.minWireBytes]; exact Nat.zero_le _
    | .optional _ =>
      rcases hv with rfl | ⟨x, rfl, _⟩
      · dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only; decide
      · dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
        simp only [BareVal.ctorIdx, ↓reduceDIte]
        simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]
        exact Nat.le_add_right 1 _
    | .list _ none =>
      rcases hv with ⟨xs, rfl, _, _⟩
      have hb := (encodeUint_size_bounds (UInt64.ofNat xs.length)).1
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.size_append]; omega
    | .list elem (some n) =>
      rcases hv with ⟨xs, rfl, hlen, hl⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      have hle := encodeList_size_ge_with elem
        (fun x hx => minWireBytes_le_encode_aux elem x hwf.1.2 hx) xs hl
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]; rw [← hlen]; exact hle
    | .map _ _ =>
      rcases hv with ⟨kvs, rfl, _, _, _⟩
      have hb := (encodeUint_size_bounds (UInt64.ofNat kvs.length)).1
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.size_append]; omega
    | .union _ =>
      rcases hv with ⟨tag, _, rfl, _⟩
      have hb := (encodeUint_size_bounds tag).1
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.size_append]; omega
    | .struct fields =>
      rcases hv with ⟨vs, rfl, hvs⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      dsimp only [ResolvedTy.minWireBytes]; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]
      exact encodeStruct_size_ge fields vs hwf.2 hvs
  termination_by structural t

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
      have hf := minWireBytes_le_encode_aux ft v hwf.1.2 hvs.1
      have hfs := encodeStruct_size_ge fst vst hwf.2 hvs.2
      unfold ResolvedTy.minWireBytes.sumFieldMinBytes encode.encodeStruct
      rw [ByteArray.size_append]; omega
    | [], _ :: _ => unfold valWfB.valStructB at hvs; exact Bool.noConfusion hvs
    | _ :: _, [] => unfold valWfB.valStructB at hvs; exact Bool.noConfusion hvs
  termination_by structural fs
end

private theorem encodeList_size_ge (elem : ResolvedTy) (xs : List BareVal)
    (hwf : elem.Wf) (hl : valWfB.valListB elem xs = true) :
    xs.length * elem.minWireBytes ≤ (encode.encodeList elem xs).size :=
  encodeList_size_ge_with elem (fun x hx => minWireBytes_le_encode_aux elem x hwf hx) xs hl

/-- Every well-formed, well-typed value meets its static minimum wire byte bound (`<= std3`). -/
public theorem minWireBytes_le_encode (t : ResolvedTy) (v : BareVal)
    (hwf : t.Wf) (hwt : WellTyped t v) : t.minWireBytes ≤ (encode t v).size :=
  minWireBytes_le_encode_aux t v hwf hwt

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
  | [], _ => by dsimp only [encode.encodeMap, encodeMapLoop]; exact Nat.zero_le _
  | (_, _) :: _, hm => by
    dsimp only [valWfB.valMapB, valMapLoop] at hm; simp only [Bool.and_eq_true] at hm
    have hk := encodeKey_size_pos hm.1.1
    have hrest := map_len_le_encodeMap hm.2
    dsimp only [encode.encodeMap] at hrest
    dsimp only [encode.encodeMap, encodeMapLoop]
    simp only [ByteArray.size_append, List.length_cons]
    omega

private theorem decodeListAt_encode_append_with (elem : ResolvedTy)
    (ihElem : ∀ x, WellTyped elem x → ∀ bs0 bs1 : ByteArray,
      decodeAt elem (bs0 ++ encode elem x ++ bs1) bs0.size =
        some (x, bs0.size + (encode elem x).size)) :
    ∀ (xs : List BareVal), valWfB.valListB elem xs = true → ∀ bs0 bs1 : ByteArray,
      decodeListAt elem xs.length (bs0 ++ encode.encodeList elem xs ++ bs1) bs0.size =
        some (xs, bs0.size + (encode.encodeList elem xs).size)
  | [], _, bs0, bs1 => by
    have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
      simp only [ByteArray.size_append]; omega
    dsimp only [List.length_nil, decodeListAt, decodeListLoop, encode.encodeList, encodeListLoop]
    simp only [hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
  | x :: tl, hl, bs0, bs1 => by
    dsimp only [valWfB.valListB, valListLoop] at hl; rw [Bool.and_eq_true] at hl
    have hx := ihElem x hl.1 bs0 (encode.encodeList elem tl ++ bs1)
    have hxs := decodeListAt_encode_append_with elem ihElem tl hl.2 (bs0 ++ encode elem x) bs1
    rw [ByteArray.size_append, ← ba_split2' bs0 (encode elem x)
      (encode.encodeList elem tl) bs1] at hxs
    dsimp only [decodeListAt, encode.encodeList] at hx hxs
    dsimp only [List.length_cons, decodeListAt, decodeListLoop, encode.encodeList, encodeListLoop]
    rw [ba_split2, hx]
    dsimp only
    rw [hxs]
    simp only [ByteArray.size_append, Nat.add_assoc]

private theorem decodeMapAt_encode_append_with (key : KeyTy) (val : ResolvedTy)
    (ihVal : ∀ vv, WellTyped val vv → ∀ bs0 bs1 : ByteArray,
      decodeAt val (bs0 ++ encode val vv ++ bs1) bs0.size =
        some (vv, bs0.size + (encode val vv).size)) :
    ∀ (kvs : List (BareVal × BareVal)), valWfB.valMapB key val kvs = true →
      ∀ bs0 bs1 : ByteArray,
      decodeMapAt key val kvs.length (bs0 ++ encode.encodeMap key val kvs ++ bs1) bs0.size =
        some (kvs, bs0.size + (encode.encodeMap key val kvs).size)
  | [], _, bs0, bs1 => by
    have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
      simp only [ByteArray.size_append]; omega
    dsimp only [List.length_nil, decodeMapAt, decodeMapLoop, encode.encodeMap, encodeMapLoop]
    simp only [hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
  | (kv, vv) :: rest, hm, bs0, bs1 => by
    dsimp only [valWfB.valMapB, valMapLoop] at hm; simp only [Bool.and_eq_true] at hm
    have hk := decodeKeyAt_encodeKey_append hm.1.1 bs0
      (encode val vv ++ encode.encodeMap key val rest ++ bs1)
    have hv := ihVal vv hm.1.2 (bs0 ++ encodeKey key kv)
      (encode.encodeMap key val rest ++ bs1)
    rw [ByteArray.size_append] at hv
    have hrest := decodeMapAt_encode_append_with key val ihVal rest hm.2
      ((bs0 ++ encodeKey key kv) ++ encode val vv) bs1
    rw [ByteArray.size_append, ByteArray.size_append] at hrest
    dsimp only [decodeMapAt, encode.encodeMap] at hk hv hrest
    have hassoc :
        bs0 ++ (encodeKey key kv ++ encode val vv ++ encodeMapLoop key (encode val) rest) ++ bs1 =
        bs0 ++ encodeKey key kv ++
          (encode val vv ++ encodeMapLoop key (encode val) rest ++ bs1) := by
      simp only [ByteArray.append_assoc]
    have hassoc2 :
        bs0 ++ encodeKey key kv ++
          (encode val vv ++ encodeMapLoop key (encode val) rest ++ bs1) =
        (bs0 ++ encodeKey key kv) ++ encode val vv ++
          (encodeMapLoop key (encode val) rest ++ bs1) := by
      simp only [ByteArray.append_assoc]
    have hassoc3 : (bs0 ++ encodeKey key kv) ++ encode val vv ++
        (encodeMapLoop key (encode val) rest ++ bs1) =
        ((bs0 ++ encodeKey key kv) ++ encode val vv) ++
          encodeMapLoop key (encode val) rest ++ bs1 := by
      simp only [ByteArray.append_assoc]
    dsimp only [List.length_cons, decodeMapAt, decodeMapLoop, encode.encodeMap, encodeMapLoop]
    rw [hassoc, hk]; dsimp only; rw [hassoc2, hv]; dsimp only; rw [hassoc3, hrest]
    simp only [ByteArray.size_append, Nat.add_assoc]

mutual
  private theorem decodeAt_encode_append_aux (t : ResolvedTy) (v : BareVal)
      (hwf : t.Wf) (hwt : WellTyped t v) (bs0 bs1 : ByteArray) :
      decodeAt t (bs0 ++ encode t v ++ bs1) bs0.size =
        some (v, bs0.size + (encode t v).size) := by
    have hv := valWfB_cases hwt
    match t with
    | .uint | .int | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64
    | .bool | .str | .enum _ =>
      exact decodeKey_rt_of rfl hwt bs0 bs1
    | .f32 =>
      rcases hv with ⟨_, rfl⟩
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [decodeU32At_encodeU32_append]; rfl
    | .f64 =>
      rcases hv with ⟨_, rfl⟩
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [decodeU64At_encodeU64_append]; rfl
    | .data none =>
      rcases hv with ⟨bs, rfl, hlt0⟩
      have hlt : bs.size < 2 ^ 64 := by simpa [u64Limit] using hlt0
      have hlen_nat : (UInt64.ofNat bs.size).toNat = bs.size := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat bs.size) bs0 (bs ++ bs1)
      have hextr := ba_extract2 bs0 (encodeUint (UInt64.ofNat bs.size)) bs bs1
      have hbd : bs0.size + (encodeUint (UInt64.ofNat bs.size)).size + bs.size ≤
          (bs0 ++ encodeUint (UInt64.ofNat bs.size) ++ (bs ++ bs1)).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ba_split2, hu]; dsimp only; rw [hlen_nat]
      simp only [hbd, ↓reduceIte, hextr]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .data (some n) =>
      rcases hv with ⟨bs, rfl, hsz⟩
      have hextr : (bs0 ++ bs ++ bs1).extract bs0.size (bs0.size + n.toNat) = bs :=
        hsz ▸ byteArray_extract_slice bs0 bs bs1
      have hbd : bs0.size + n.toNat ≤ (bs0 ++ bs ++ bs1).size := by
        simp only [ByteArray.size_append, hsz]; omega
      unfold decodeAt; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]; dsimp only [id]
      simp only [hbd, ↓reduceIte, hextr, hsz]
    | .void =>
      dsimp only at hv; rw [hv]
      have hle : bs0.size ≤ (bs0 ++ ByteArray.empty ++ bs1).size := by
        simp only [ByteArray.size_append]; omega
      unfold decodeAt; rw [encode.eq_def]; dsimp only
      simp only [hle, ↓reduceIte, ByteArray.size_empty, Nat.add_zero]
    | .optional inner =>
      rcases hv with rfl | ⟨x, rfl, hx_wt⟩
      · have hlt : bs0.size < (bs0 ++ [0].toByteArray ++ bs1).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hget := ba_getElem_byte 0 bs0 bs1 hlt
        unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
        simp only [hlt, ↓reduceDIte, hget, beq_self_eq_true, ↓reduceIte,
          List.size_toByteArray, List.length_singleton]
      · have hinner_wf : inner.Wf := by
          unfold ResolvedTy.Wf ResolvedTy.wfB at hwf; rw [Bool.and_eq_true] at hwf
          exact hwf.2
        have hlt : bs0.size < (bs0 ++ ([1].toByteArray ++ encode inner x) ++ bs1).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hlt2 : 0 < ([1].toByteArray ++ encode inner x).size := by
          simp only [ByteArray.size_append, List.size_toByteArray, List.length_singleton]; omega
        have hget : (bs0 ++ ([1].toByteArray ++ encode inner x) ++ bs1)[bs0.size]'hlt = 1 := by
          have h0 :=
            byteArray_getElem_append_mid bs0 ([1].toByteArray ++ encode inner x) bs1 0 hlt2
          rw [ByteArray.getElem_append_left (by decide : 0 < [1].toByteArray.size)] at h0
          simpa using h0
        have ih := decodeAt_encode_append_aux inner x hinner_wf hx_wt (bs0 ++ [1].toByteArray) bs1
        rw [ByteArray.size_append, List.size_toByteArray, List.length_singleton,
          ← ba_split2' bs0 [1].toByteArray (encode inner x) bs1,
          ← ba_split2 bs0 [1].toByteArray (encode inner x) bs1] at ih
        have henc : encode (.optional inner) (.optional (some x)) =
            [1].toByteArray ++ encode inner x := by
          rw [encode.eq_def]; simp only [BareVal.ctorIdx, ↓reduceDIte]
        rw [henc]; unfold decodeAt
        simp only [hlt, ↓reduceDIte]
        simp only [hget, beq_false_of_ne (by decide : (1 : UInt8) ≠ 0), Bool.false_eq_true,
          ↓reduceIte, beq_self_eq_true, ih, ByteArray.size_append, List.size_toByteArray,
          List.length_singleton, Nat.add_assoc]
    | .list elem none =>
      rcases hv with ⟨xs, rfl, hlt0, hl⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      have helem_ne : elem ≠ .void := fun hz => by subst hz; cases hwf.1.1
      have hcnt_lt : xs.length < 2 ^ 64 := by simpa [u64Limit] using hlt0
      have hcnt_nat : (UInt64.ofNat xs.length).toNat = xs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcnt_lt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat xs.length) bs0
        (encode.encodeList elem xs ++ bs1)
      have hlen_bd := list_len_le_encodeList hwf.1.2 helem_ne hl
      have hguard : xs.length ≤
          (bs0 ++ encodeUint (UInt64.ofNat xs.length) ++
            (encode.encodeList elem xs ++ bs1)).size -
          (bs0.size + (encodeUint (UInt64.ofNat xs.length)).size) := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeListAt_encode_append_with elem
        (fun x hx => decodeAt_encode_append_aux elem x hwf.1.2 hx) xs hl
        (bs0 ++ encodeUint (UInt64.ofNat xs.length)) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint (UInt64.ofNat xs.length))
        (encode.encodeList elem xs) bs1] at hrec
      dsimp only [decodeListAt, encode.encodeList] at hrec hu hguard
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ba_split2, hu]; dsimp only; rw [hcnt_nat]
      simp only [hguard, ↓reduceIte, hrec]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .list elem (some n) =>
      rcases hv with ⟨xs, rfl, hlen, hl⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      have helem_ne : elem ≠ .void := fun hz => by subst hz; cases hwf.1.1
      have hlen_bd := list_len_le_encodeList hwf.1.2 helem_ne hl
      have hguard : n.toNat ≤ (bs0 ++ encode.encodeList elem xs ++ bs1).size - bs0.size := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeListAt_encode_append_with elem
        (fun x hx => decodeAt_encode_append_aux elem x hwf.1.2 hx) xs hl bs0 bs1
      dsimp only [decodeListAt, encode.encodeList] at hrec hguard
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      simp only [hguard, ↓reduceIte]; rw [← hlen, hrec]
    | .map key val =>
      rcases hv with ⟨kvs, rfl, hlt0, hnodup, hm⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      have hcnt_lt : kvs.length < 2 ^ 64 := by simpa [u64Limit] using hlt0
      have hcnt_nat : (UInt64.ofNat kvs.length).toNat = kvs.length := by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hcnt_lt]
      have hu := decodeUintAt_encodeUint_append (UInt64.ofNat kvs.length) bs0
        (encode.encodeMap key val kvs ++ bs1)
      have hlen_bd := map_len_le_encodeMap hm
      have hguard : kvs.length ≤
          (bs0 ++ encodeUint (UInt64.ofNat kvs.length) ++
            (encode.encodeMap key val kvs ++ bs1)).size -
          (bs0.size + (encodeUint (UInt64.ofNat kvs.length)).size) := by
        simp only [ByteArray.size_append]; omega
      have hrec := decodeMapAt_encode_append_with key val
        (fun vv hvv => decodeAt_encode_append_aux val vv hwf.2 hvv) kvs hm
        (bs0 ++ encodeUint (UInt64.ofNat kvs.length)) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint (UInt64.ofNat kvs.length))
        (encode.encodeMap key val kvs) bs1] at hrec
      dsimp only [decodeMapAt, encode.encodeMap] at hrec hu hguard
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ba_split2, hu]; dsimp only; rw [hcnt_nat]
      simp only [hguard, ↓reduceIte, hrec]
      simp only [hnodup, ↓reduceIte, ByteArray.size_append, Nat.add_assoc]
    | .union arms =>
      rcases hv with ⟨tag, payload, rfl, hu_wt⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      have hu := decodeUintAt_encodeUint_append tag bs0 (encode.encodeUnion tag payload arms ++ bs1)
      have harm := decodeUnionArms_encode_append tag payload arms hwf.2 hu_wt
        (bs0 ++ encodeUint tag) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encodeUint tag)
        (encode.encodeUnion tag payload arms) bs1] at harm
      unfold decodeAt; rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ba_split2, hu]; dsimp only
      rw [harm]; simp only [ByteArray.size_append, Nat.add_assoc]
    | .struct fields =>
      rcases hv with ⟨vs, rfl, hvs⟩
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      have hrec := decodeStructFields_encode_append fields vs hwf.2 hvs bs0 bs1
      unfold decodeAt; rw [encode.eq_def]; dsimp only
      simp only [BareVal.ctorIdx, ↓reduceDIte]; rw [hrec]
  termination_by structural t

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
        rw [decodeAt_encode_append_aux ty payload hwf.1 hu bs0 bs1]
      · have hbeq : (t == tag) = false := beq_false_of_ne hteq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hu ⊢
        exact decodeUnionArms_encode_append tag payload rest hwf.2 hu bs0 bs1
  termination_by structural arms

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
      have hf :=
        decodeAt_encode_append_aux ft v hwf.1.2 hvs.1 bs0 (encode.encodeStruct fst vst ++ bs1)
      have hfs := decodeStructFields_encode_append fst vst hwf.2 hvs.2 (bs0 ++ encode ft v) bs1
      rw [ByteArray.size_append, ← ba_split2' bs0 (encode ft v)
        (encode.encodeStruct fst vst) bs1] at hfs
      unfold decodeStructFields encode.encodeStruct
      rw [ba_split2, hf]; dsimp only; rw [hfs]; simp only [ByteArray.size_append, Nat.add_assoc]
    | [], _ :: _ => unfold valWfB.valStructB at hvs; exact Bool.noConfusion hvs
    | _ :: _, [] => unfold valWfB.valStructB at hvs; exact Bool.noConfusion hvs
  termination_by structural fs
end

/-- Generalized round-trip theorem for any well-formed `t` and well-typed `v` (`<= std3`). -/
public theorem decodeAt_encode_append (t : ResolvedTy) (v : BareVal)
    (hwf : t.Wf) (hwt : WellTyped t v) (bs0 bs1 : ByteArray) :
    decodeAt t (bs0 ++ encode t v ++ bs1) bs0.size =
      some (v, bs0.size + (encode t v).size) :=
  decodeAt_encode_append_aux t v hwf hwt bs0 bs1

/-- Standalone wire round-trip: decoding `encode t v` at offset `0` recovers `(v, size)`. -/
public theorem decode_encode {t : ResolvedTy} {v : BareVal} (hwf : t.Wf) (hwt : WellTyped t v) :
    decodeAt t (encode t v) 0 = some (v, (encode t v).size) := by
  simpa using decodeAt_encode_append t v hwf hwt ByteArray.empty ByteArray.empty

/-- Whole-buffer round-trip: `decodeExact t (encode t v) = some v` (`<= std3`). -/
public theorem decodeExact_encode {t : ResolvedTy} {v : BareVal} (hwf : t.Wf)
    (hwt : WellTyped t v) :
    decodeExact t (encode t v) = some v := by
  dsimp only [decodeExact]; rw [decode_encode hwf hwt]; dsimp only; rw [beq_self_eq_true]; rfl

private theorem encode_of_decodeListAt_with (elem : ResolvedTy) (bs : ByteArray)
    (ihElem : ∀ pos endPos v, decodeAt elem bs pos = some (v, endPos) →
      WellTyped elem v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode elem v) :
    ∀ (n pos endPos : Nat) (xs : List BareVal),
      decodeListAt elem n bs pos = some (xs, endPos) →
      xs.length = n ∧ valWfB.valListB elem xs = true ∧
        pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode.encodeList elem xs
  | 0, pos, endPos, xs, h => by
    dsimp only [decodeListAt, decodeListLoop] at h
    obtain ⟨hle, h⟩ := ite_none_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, Nat.le_refl pos, hle,
      by dsimp only [encode.encodeList, encodeListLoop]; simp⟩
  | k + 1, pos, endPos, xs, h => by
    dsimp only [decodeListAt, decodeListLoop] at h
    frecipe peelSome (decodeAt elem bs pos) ⟨x, mid⟩ h hx
    frecipe peelSome (decodeListLoop (decodeAt elem) k bs mid) ⟨tl, ep⟩ h hxs
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rcases ihElem pos _ _ hx with ⟨hxwt, h1, _, hexX⟩
    rcases encode_of_decodeListAt_with elem bs ihElem k _ _ _ hxs with
      ⟨hlen, htwt, h2, hle, hexT⟩
    unfold WellTyped at hxwt
    refine ⟨by simp [hlen],
      by dsimp only [valWfB.valListB, valListLoop]; rw [hxwt]; exact htwt, by omega, hle, ?_⟩
    rw [ByteArray.extract_eq_extract_append_extract _ h1 h2, hexX, hexT]
    rfl

private theorem encode_of_decodeMapAt_with (key : KeyTy) (val : ResolvedTy) (bs : ByteArray)
    (ihVal : ∀ pos endPos v, decodeAt val bs pos = some (v, endPos) →
      WellTyped val v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode val v) :
    ∀ (n pos endPos : Nat) (kvs : List (BareVal × BareVal)),
      decodeMapAt key val n bs pos = some (kvs, endPos) →
      kvs.length = n ∧ valWfB.valMapB key val kvs = true ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeMap key val kvs
  | 0, pos, endPos, kvs, h => by
    dsimp only [decodeMapAt, decodeMapLoop] at h
    obtain ⟨hle, h⟩ := ite_none_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, Nat.le_refl pos, hle,
      by dsimp only [encode.encodeMap, encodeMapLoop]; simp⟩
  | k + 1, pos, endPos, kvs, h => by
    dsimp only [decodeMapAt, decodeMapLoop] at h
    frecipe peelSome (decodeKeyAt key bs pos) ⟨kv, mid1⟩ h hk
    frecipe peelSome (decodeAt val bs mid1) ⟨vv, mid2⟩ h hv
    frecipe peelSome (decodeMapLoop key (decodeAt val) k bs mid2) ⟨rest, ep⟩ h hrest
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    rcases encodeKey_of_decodeKeyAt hk with ⟨hkwt, hlt1, _, hexK⟩
    rcases ihVal _ _ _ hv with ⟨hvwt, h2, _, hexV⟩
    rcases encode_of_decodeMapAt_with key val bs ihVal k _ _ _ hrest with
      ⟨hlen, hrwt, h3, hle, hexR⟩
    unfold WellTyped at hvwt
    refine ⟨by simp [hlen],
      by dsimp only [valWfB.valMapB, valMapLoop]; rw [hkwt, hvwt]; exact hrwt, by omega, hle, ?_⟩
    rw [ByteArray.extract_eq_extract_append_extract _ (by omega) h3,
      ByteArray.extract_eq_extract_append_extract _ (by omega) h2, hexK, hexV, hexR]
    rfl

mutual
  private theorem encode_of_decodeAt_aux (t : ResolvedTy) (bs : ByteArray) (pos endPos : Nat)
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
      exact ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; rfl, Nat.le_of_lt h1, h2,
        by unfold encode; exact hex⟩
    | .f64 =>
      unfold decodeAt at h; dsimp only at h
      rcases wrap_canon (fun hd => by
        rcases encodeU64_of_decodeU64At hd with ⟨rfl, h2, hex⟩; exact ⟨by omega, h2, hex⟩) h with
        ⟨x, rfl, h1, h2, hex⟩
      exact ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; rfl, Nat.le_of_lt h1, h2,
        by unfold encode; exact hex⟩
    | .data none =>
      unfold decodeAt at h
      frecipe peelSome (decodeUintAt bs pos) ⟨len, dataPos⟩ h hd
      obtain ⟨hbd, h⟩ := ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexLen⟩
      have hsz : (bs.extract dataPos (dataPos + len.toNat)).size = len.toNat := by
        simp [ByteArray.size_extract]; omega
      have hlt64 : (bs.extract dataPos (dataPos + len.toNat)).size < u64Limit := by
        rw [hsz]; exact len.toNat_lt
      have hlen_eq : UInt64.ofNat (bs.extract dataPos (dataPos + len.toNat)).size = len := by
        rw [hsz]; exact UInt64.ofNat_toNat
      refine ⟨by
        dsimp only [WellTyped]; rw [valWfB.eq_def]; exact dite_rfl_true (decide_eq_true hlt64),
        by omega, hbd, ?_⟩
      rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.extract_eq_extract_append_extract dataPos (by omega) (by omega),
        hexLen, hlen_eq]
    | .data (some n) =>
      unfold decodeAt at h
      obtain ⟨hbd, h⟩ := ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hsz : (bs.extract pos (pos + n.toNat)).size = n.toNat := by
        simp [ByteArray.size_extract]; omega
      exact ⟨by
        dsimp only [WellTyped]; rw [valWfB.eq_def]; exact dite_rfl_true (beq_iff_eq.mpr hsz),
        by omega, hbd, by unfold encode; rfl⟩
    | .void =>
      unfold decodeAt at h
      obtain ⟨hle, h⟩ := ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; rfl, Nat.le_refl pos, hle,
        by unfold encode; simp⟩
    | .optional inner =>
      have hinner_wf : inner.Wf := by
        unfold ResolvedTy.Wf ResolvedTy.wfB at hwf; rw [Bool.and_eq_true] at hwf; exact hwf.2
      unfold decodeAt at h; by_cases hpos : pos < bs.size
      · simp only [hpos, ↓reduceDIte] at h; by_cases h0 : bs[pos] = 0
        · simp only [beq_iff_eq.mpr h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; exact dite_rfl_true rfl,
            Nat.le_succ pos, hpos, ?_⟩
          rw [ByteArray.extract_add_one hpos, h0]; unfold encode; rfl
        · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases h1 : bs[pos] = 1
          · simp only [beq_iff_eq.mpr h1, ↓reduceIte] at h
            frecipe peelSome (decodeAt inner bs (pos + 1)) ⟨x, ep⟩ h hdec
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            rcases encode_of_decodeAt_aux inner bs (pos + 1) _ _ hinner_wf hdec with
              ⟨hxwt, hle1, hle2, hex⟩
            refine ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; exact dite_rfl_true hxwt,
              by omega, hle2, ?_⟩
            rw [ByteArray.extract_eq_extract_append_extract (pos + 1) (by omega) hle1,
              ByteArray.extract_add_one hpos, h1, hex]
            conv => rhs; rw [encode.eq_def]; simp only [BareVal.ctorIdx, ↓reduceDIte]
          · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at h
            exact False.elim (none_ne_some h)
      · simp only [hpos, ↓reduceDIte] at h; exact False.elim (none_ne_some h)
    | .list elem none =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeAt at h
      frecipe peelSome (decodeUintAt bs pos) ⟨cnt, itemsPos⟩ h hd
      obtain ⟨_, h⟩ := ite_none_some h
      frecipe peelSome (decodeListLoop (decodeAt elem) cnt.toNat bs itemsPos) ⟨xs, ep⟩ h hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexCnt⟩
      rcases encode_of_decodeListAt_with elem bs
        (fun p e x hx => encode_of_decodeAt_aux elem bs p e x hwf.1.2 hx)
        cnt.toNat itemsPos _ _ hdec with ⟨hxs_len, hxs_wt, hpos1, hle1, hexList⟩
      have hlt64 : ∀ xs : List BareVal, xs.length = cnt.toNat → xs.length < u64Limit :=
        fun _ h => h ▸ cnt.toNat_lt
      have hcnt_eq : ∀ xs : List BareVal, xs.length = cnt.toNat →
          UInt64.ofNat xs.length = cnt := fun _ h => h ▸ UInt64.ofNat_toNat
      refine ⟨by
        dsimp only [WellTyped]; rw [valWfB.eq_def]; apply dite_rfl_true; dsimp only
        rw [Bool.and_eq_true]; exact ⟨decide_eq_true (hlt64 _ hxs_len), hxs_wt⟩,
        by omega, hle1, ?_⟩
      rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.extract_eq_extract_append_extract itemsPos (by omega) hpos1,
        hexCnt, hexList, ← hcnt_eq _ hxs_len]
      rfl
    | .list elem (some n) =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeAt at h
      obtain ⟨_, h⟩ := ite_none_some h
      frecipe peelSome (decodeListLoop (decodeAt elem) n.toNat bs pos) ⟨xs, ep⟩ h hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeListAt_with elem bs
        (fun p e x hx => encode_of_decodeAt_aux elem bs p e x hwf.1.2 hx)
        n.toNat pos _ _ hdec with ⟨hxs_len, hxs_wt, hpos1, hle1, hexList⟩
      exact ⟨by
        dsimp only [WellTyped]; rw [valWfB.eq_def]; apply dite_rfl_true; dsimp only
        rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr hxs_len, hxs_wt⟩,
        hpos1, hle1, by unfold encode; exact hexList⟩
    | .map key val =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold decodeAt at h
      frecipe peelSome (decodeUintAt bs pos) ⟨cnt, itemsPos⟩ h hd
      obtain ⟨_, h⟩ := ite_none_some h
      frecipe peelSome (decodeMapLoop key (decodeAt val) cnt.toNat bs itemsPos) ⟨kvs, ep⟩ h hdec
      obtain ⟨hnodup, h⟩ := ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexCnt⟩
      rcases encode_of_decodeMapAt_with key val bs
        (fun p e x hx => encode_of_decodeAt_aux val bs p e x hwf.2 hx)
        cnt.toNat itemsPos _ _ hdec with ⟨hkvs_len, hkvs_wt, hpos1, hle1, hexMap⟩
      have hlt64 : ∀ kvs : List (BareVal × BareVal), kvs.length = cnt.toNat →
          kvs.length < u64Limit := fun _ h => h ▸ cnt.toNat_lt
      have hcnt_eq : ∀ kvs : List (BareVal × BareVal), kvs.length = cnt.toNat →
          UInt64.ofNat kvs.length = cnt := fun _ h => h ▸ UInt64.ofNat_toNat
      refine ⟨by
        dsimp only [WellTyped]; rw [valWfB.eq_def]; apply dite_rfl_true; dsimp only
        simp only [Bool.and_eq_true]
        exact ⟨⟨decide_eq_true (hlt64 _ hkvs_len), hnodup⟩, hkvs_wt⟩,
        by omega, hle1, ?_⟩
      rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.extract_eq_extract_append_extract itemsPos (by omega) hpos1,
        hexCnt, hexMap, ← hcnt_eq _ hkvs_len]
      rfl
    | .union arms =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold decodeAt at h
      frecipe peelSome (decodeUintAt bs pos) ⟨tag, armPos⟩ h hd
      rcases encodeUint_of_decodeUintAt hd with ⟨hlt, _, hexTag⟩
      rcases encode_of_decodeUnionArms tag arms bs armPos endPos v hwf.2 h with
        ⟨payload, rfl, hwtU, hpos1, hle1, hexArm⟩
      refine ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; exact dite_rfl_true hwtU,
        by omega, hle1, ?_⟩
      rw [encode.eq_def]; dsimp only; simp only [BareVal.ctorIdx, ↓reduceDIte]
      rw [ByteArray.extract_eq_extract_append_extract armPos (by omega) hpos1, hexTag, hexArm]
    | .struct fields =>
      unfold ResolvedTy.Wf ResolvedTy.wfB at hwf
      simp only [Bool.and_eq_true] at hwf
      unfold decodeAt at h
      frecipe peelSome (decodeStructFields fields bs pos) ⟨vs, ep⟩ h hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeStructFields fields bs pos _ _ hwf.2 hdec with
        ⟨hwtS, h1, h2, hexS⟩
      exact ⟨by dsimp only [WellTyped]; rw [valWfB.eq_def]; exact dite_rfl_true hwtS, h1, h2,
        by unfold encode; exact hexS⟩
  termination_by structural t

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
        simp only [hbeq, ↓reduceIte] at h
        frecipe peelSome (decodeAt ty bs pos) ⟨payload, ep⟩ h hdec
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        rcases encode_of_decodeAt_aux ty bs pos _ _ hwf.1 hdec with ⟨hwt, hpos1, hle, hex⟩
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
  termination_by structural arms

  private theorem encode_of_decodeStructFields (fs : List (String × ResolvedTy))
      (bs : ByteArray) (pos endPos : Nat) (vs : List BareVal)
      (hwf : ResolvedTy.wfB.wfFieldList fs = true)
      (h : decodeStructFields fs bs pos = some (vs, endPos)) :
      valWfB.valStructB fs vs = true ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧
        bs.extract pos endPos = encode.encodeStruct fs vs := by match fs with
    | [] =>
      unfold decodeStructFields at h
      obtain ⟨hle, h⟩ := ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨by unfold valWfB.valStructB; rfl, Nat.le_refl pos, hle,
        by unfold encode.encodeStruct; simp⟩
    | (_, ft) :: rest =>
      unfold ResolvedTy.wfB.wfFieldList at hwf
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      unfold decodeStructFields at h
      frecipe peelSome (decodeAt ft bs pos) ⟨v1, mid⟩ h hv
      frecipe peelSome (decodeStructFields rest bs mid) ⟨vst, ep⟩ h hvs
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      rcases encode_of_decodeAt_aux ft bs pos _ _ hwf.1.2 hv with ⟨hwt1, h1, _, hex1⟩
      rcases encode_of_decodeStructFields rest bs _ _ _ hwf.2 hvs with
        ⟨hwtR, h2, hle, hexR⟩
      unfold WellTyped at hwt1
      refine ⟨by unfold valWfB.valStructB; rw [hwt1, hwtR]; rfl, by omega, hle, ?_⟩
      rw [ByteArray.extract_eq_extract_append_extract _ h1 h2, hex1, hexR]
      conv => rhs; unfold encode.encodeStruct
  termination_by structural fs
end

/-- Complete canonicality of `decodeAt`: accepted wire slices imply `WellTyped` and
re-encode identically to `bs.extract pos endPos` (`<= std3`). -/
public theorem encode_of_decodeAt (t : ResolvedTy) (bs : ByteArray) (pos endPos : Nat)
    (v : BareVal) (hwf : t.Wf) (h : decodeAt t bs pos = some (v, endPos)) :
    WellTyped t v ∧ pos ≤ endPos ∧ endPos ≤ bs.size ∧ bs.extract pos endPos = encode t v :=
  encode_of_decodeAt_aux t bs pos endPos v hwf h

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
  dsimp only [decodeExact] at h
  frecipe peelSome (decodeAt t bs 0) ⟨v0, ep⟩ h hdec
  obtain ⟨hbeq, h⟩ := ite_none_some h
  have heq : ep = bs.size := beq_iff_eq.mp hbeq
  rcases encode_of_decodeAt t bs 0 _ _ hwf hdec with ⟨hwt, _, _, hex⟩
  simp only [Option.some.injEq] at h; subst h
  rw [heq] at hex; exact ⟨hwt, by simpa using hex.symm⟩

/-- Exact bidirectional soundness + completeness + canonicality of `decodeExact` (`<= std3`). -/
public theorem decodeExact_encode_iff {t : ResolvedTy} {bs : ByteArray} {v : BareVal} (hwf : t.Wf) :
    decodeExact t bs = some v ↔ WellTyped t v ∧ encode t v = bs :=
  ⟨encode_of_decodeExact hwf, fun ⟨hwt, heq⟩ => heq ▸ decodeExact_encode hwf hwt⟩

end LeanQbe.T.Frontend.Bare
