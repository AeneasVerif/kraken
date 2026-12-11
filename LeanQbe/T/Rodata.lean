/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import Kraken.Separation

/-!
# First-Class Read-Only Data (`.rodata`) Definitions & Layout (`Rodata`)

PIC-clean read-only data objects (`RodataItem`, `RodataDef`), immutable read-only memory state
(`RoEnv`, `RoState`, `RoState.Extends`, `roLoadMem`), separation-logic layout (`rodataMem`), and
deterministic linear packing (`packRodata`) for `LeanQbe.T`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open Std Std.ExtHashMap

/-- One atomic PIC initializer fragment inside a read-only data object. -/
inductive RodataItem where
  /-- Verbatim little-endian bytes (`ByteArray` keeps `.olean` size `O(1)`). -/
  | bytes (data : ByteArray)
  /-- Zero-filled run of `len` bytes (`O(1)` AST representation). -/
  | zero (len : Nat)
  deriving Inhabited

/-- Structural boolean equality on `RodataItem`. -/
def RodataItem.beq : RodataItem → RodataItem → Bool
  | .bytes a, .bytes b => a.data == b.data
  | .zero m, .zero n => m == n
  | _, _ => false

instance : BEq RodataItem := ⟨RodataItem.beq⟩

/-- Byte length of a single `RodataItem` without materializing byte lists. -/
def RodataItem.byteSize : RodataItem → Nat
  | .bytes d => d.size
  | .zero n => n

/-- Materialize a `RodataItem` into its little-endian byte list. -/
def RodataItem.evalBytes : RodataItem → List UInt8
  | .bytes d => d.data.toList
  | .zero n => List.replicate n 0

/-- Named, aligned, immutable read-only data symbol in a `Module`. -/
structure RodataDef where
  name : Sym
  align : Nat := 1
  items : List RodataItem
  isGlobal : Bool := false
  deriving BEq, Inhabited

/-- Total byte length of a list of `RodataItem`s. -/
def RodataItem.listByteSize : List RodataItem → Nat
  | [] => 0
  | it :: rest => it.byteSize + listByteSize rest

/-- Total byte length of a `RodataDef`. -/
def RodataDef.byteSize (d : RodataDef) : Nat :=
  RodataItem.listByteSize d.items

/-- Alignment check: power of two in `[1, 4096]` so 4 KiB page-aligned images preserve alignment. -/
def RodataDef.alignOk (d : RodataDef) : Bool :=
  0 < d.align && (d.align &&& (d.align - 1)) == 0 && d.align <= 4096

/-- Materialize a list of `RodataItem`s into little-endian bytes. -/
def RodataItem.listEvalBytes : List RodataItem → List UInt8
  | [] => []
  | it :: rest => it.evalBytes ++ listEvalBytes rest

/-- Materialize a `RodataDef` into little-endian bytes. -/
def RodataDef.evalBytes (d : RodataDef) : List UInt8 :=
  RodataItem.listEvalBytes d.items

/-- Materialize a `RodataDef` into a `ByteArray` for emission and execution. -/
def RodataDef.evalByteArray (d : RodataDef) : ByteArray :=
  d.items.foldl (fun acc it =>
    match it with
    | .bytes bs => acc ++ bs
    | .zero n => acc ++ ByteArray.mk (Array.replicate n 0)) ByteArray.empty

/-- Construct a `RodataDef` from a `ByteArray`. -/
def RodataDef.ofBytes (name : Sym) (bs : ByteArray) (align : Nat := 1)
    (isGlobal : Bool := false) : RodataDef :=
  { name, align, items := [.bytes bs], isGlobal }

/-- Construct a `RodataDef` from a list of little-endian `UInt32` values. -/
def RodataDef.ofU32s (name : Sym) (xs : List UInt32) (align : Nat := 4)
    (isGlobal : Bool := false) : RodataDef :=
  let bs := xs.foldl (fun acc w =>
    acc.push (UInt8.ofNat (w.toNat &&& 0xFF))
      |>.push (UInt8.ofNat ((w.toNat >>> 8) &&& 0xFF))
      |>.push (UInt8.ofNat ((w.toNat >>> 16) &&& 0xFF))
      |>.push (UInt8.ofNat ((w.toNat >>> 24) &&& 0xFF))) ByteArray.empty
  RodataDef.ofBytes name bs align isGlobal

/-- Construct a `RodataDef` from a list of little-endian `UInt64` values. -/
def RodataDef.ofU64s (name : Sym) (xs : List UInt64) (align : Nat := 8)
    (isGlobal : Bool := false) : RodataDef :=
  let bs := xs.foldl (fun acc w =>
    let n := w.toNat
    acc.push (UInt8.ofNat (n &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 8) &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 16) &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 24) &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 32) &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 40) &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 48) &&& 0xFF))
      |>.push (UInt8.ofNat ((n >>> 56) &&& 0xFF))) ByteArray.empty
  RodataDef.ofBytes name bs align isGlobal

/-- Partial address assignment for module `.rodata` symbols. -/
abbrev RoEnv : Type := Sym → Option (BitVec 64)

/-- Immutable read-only data state shared across a whole module execution. -/
structure RoState where
  addr : RoEnv
  mem : Mem 64

/-- Empty read-only state (no symbols, empty read-only memory). -/
def RoState.empty : RoState := ⟨fun _ => none, ∅⟩

/-- `ro₂` extends `ro₁` when every symbol binding and mapped byte of `ro₁` is preserved in `ro₂`. -/
structure RoState.Extends (ro₁ ro₂ : RoState) : Prop where
  addr_mono : ∀ sym p, ro₁.addr sym = some p → ro₂.addr sym = some p
  mem_mono : ∀ (k : BitVec 64) (b : UInt8), ro₁.mem[k]? = some b → ro₂.mem[k]? = some b

/-- SLRO read memory combining immutable `ro` and mutable `m`.
In `Std.ExtHashMap`, right operand `m` takes precedence on overlap; whenever `m.inter ro = ∅`,
`roLoadMem ro m = m.union ro`. -/
abbrev roLoadMem (ro m : Mem 64) : Mem 64 := ro.union m

/-- Separation-logic layout predicate for a list of `.rodata` definitions under `addr`. -/
def rodataMem (addr : RoEnv) : List RodataDef → Mem 64 → Prop
  | [] => emp
  | d :: ds => fun m =>
      ∃ p, addr d.name = some p ∧ 0 < d.align ∧ d.align ∣ p.toNat ∧
        p.toNat + d.byteSize < 2 ^ 64 ∧
        (Eq ((d.evalBytes).At p) ⋆ rodataMem addr ds) m

/-- Round `n` up to the next multiple of `align` (identity if `align = 0`). -/
def alignUp (n align : Nat) : Nat :=
  if align == 0 then n
  else
    let rem := n % align
    if rem == 0 then n else n + (align - rem)

/-- Linearly pack a list of `RodataDef`s starting from byte cursor `cur` into an `RoState`. -/
def packRodataAux (cur : Nat) : List RodataDef → Except String (RoState × Nat)
  | [] => .ok (RoState.empty, cur)
  | d :: ds =>
    if !d.alignOk then
      .error s!"packRodata: invalid alignment {d.align} for {d.name}"
    else
      let aligned := alignUp cur d.align
      let sz := d.byteSize
      if !(aligned + sz < 2 ^ 64) then
        .error s!"packRodata: address overflow for {d.name}"
      else
        let p := BitVec.ofNat 64 aligned
        match packRodataAux (aligned + sz) ds with
        | .error e => .error e
        | .ok (rest, endCur) =>
          let addr' : RoEnv := fun s => if s == d.name then some p else rest.addr s
          let mem' : Mem 64 := (d.evalBytes.At p).union rest.mem
          .ok (⟨addr', mem'⟩, endCur)

/-- Pack a list of `RodataDef`s with distinct names starting at `base` into an `RoState`. -/
def packRodata (base : BitVec 64) (ds : List RodataDef) : Except String RoState :=
  if !listNodup (ds.map RodataDef.name) then
    .error "packRodata: duplicate rodata symbol name"
  else
    match packRodataAux base.toNat ds with
    | .error e => .error e
    | .ok (ro, _) => .ok ro

/-- Metadata for one packed `.rodata` symbol inside a contiguous `.rodata` byte image. -/
structure RodataEntry where
  name : Sym
  offset : Nat
  size : Nat
  align : Nat
  isGlobal : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Contiguous little-endian `.rodata` byte image packed with per-symbol alignment padding. -/
structure PackedRodata where
  bytes : ByteArray
  entries : List RodataEntry
  maxAlign : Nat
  deriving Inhabited

/-- Append `n` zero bytes to `buf`. -/
def appendZeroBytes (buf : ByteArray) (n : Nat) : ByteArray :=
  if n == 0 then buf else buf ++ ByteArray.mk (Array.replicate n 0)

/-- Linearly pack `ds` starting at byte offset `0` into a contiguous `PackedRodata` image. -/
def packRodataImageAux (maxAl : Nat) (buf : ByteArray) (acc : List RodataEntry) :
    List RodataDef → Except String PackedRodata
  | [] => .ok { bytes := buf, entries := acc.reverse, maxAlign := maxAl }
  | d :: ds =>
    if !d.alignOk then
      .error s!"packRodataImage: invalid alignment {d.align} for {d.name}"
    else
      let aligned := alignUp buf.size d.align
      let pad := aligned - buf.size
      let bs := d.evalByteArray
      let buf' := appendZeroBytes buf pad ++ bs
      let ent : RodataEntry :=
        { name := d.name, offset := aligned, size := bs.size, align := d.align,
          isGlobal := d.isGlobal }
      packRodataImageAux (max maxAl d.align) buf' (ent :: acc) ds

/-- Pack a list of `RodataDef`s with distinct non-empty names into a contiguous `PackedRodata`
byte image suitable for both ELF64 `.rodata` emission and NX `RoCodeImage` construction. -/
def packRodataImage (ds : List RodataDef) : Except String PackedRodata :=
  if !listNodup (ds.map RodataDef.name) then
    .error "packRodataImage: duplicate rodata symbol name"
  else if ds.any (fun d => d.name.isEmpty) then
    .error "packRodataImage: empty rodata symbol name"
  else
    packRodataImageAux 1 ByteArray.empty [] ds

end LeanQbe.T
