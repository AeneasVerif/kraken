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

/-- Relocation patch record derived deterministically from `RodataItem`s. -/
structure RoReloc where
  offset : Nat
  target : Sym
  addend : Int64 := 0
  isCode : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One atomic initializer fragment inside a read-only (`.rodata` / `.data.rel.ro`) object. -/
inductive RodataItem where
  /-- Verbatim little-endian bytes (`ByteArray` keeps `.olean` size `O(1)`). -/
  | bytes (data : ByteArray)
  /-- Zero-filled run of `len` bytes (`O(1)` AST representation). -/
  | zero (len : Nat)
  /-- 8-byte little-endian code pointer (`R_X86_64_64` / `R_AARCH64_ABS64`). -/
  | fnPtr (sym : Sym)
  /-- 8-byte little-endian `.rodata`/`.data.rel.ro` pointer with signed byte addend. -/
  | roPtr (sym : Sym) (addend : Int64 := 0)
  deriving Inhabited

/-- Structural boolean equality on `RodataItem`. -/
def RodataItem.beq : RodataItem → RodataItem → Bool
  | .bytes a, .bytes b => a.data == b.data
  | .zero m, .zero n => m == n
  | .fnPtr s₁, .fnPtr s₂ => s₁ == s₂
  | .roPtr s₁ a₁, .roPtr s₂ a₂ => s₁ == s₂ && a₁ == a₂
  | _, _ => false

instance : BEq RodataItem := ⟨RodataItem.beq⟩

/-- Byte length of a single `RodataItem` without materializing byte lists. -/
def RodataItem.byteSize : RodataItem → Nat
  | .bytes d => d.size
  | .zero n => n
  | .fnPtr _ => 8
  | .roPtr _ _ => 8

/-- Materialize a `RodataItem` into its little-endian placeholder byte list (8 zero bytes for
relocatable pointer items). -/
def RodataItem.evalBytes : RodataItem → List UInt8
  | .bytes d => d.data.toList
  | .zero n => List.replicate n 0
  | .fnPtr _ => List.replicate 8 0
  | .roPtr _ _ => List.replicate 8 0

/-- True iff this item requires a 64-bit link/load-time pointer relocation. -/
def RodataItem.hasReloc : RodataItem → Bool
  | .fnPtr _ | .roPtr _ _ => true
  | .bytes _ | .zero _ => false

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
    | .zero n => acc ++ ByteArray.mk (Array.replicate n 0)
    | .fnPtr _ | .roPtr _ _ => acc ++ ByteArray.mk (Array.replicate 8 0)) ByteArray.empty

/-- True iff `d` contains at least one `.fnPtr` or `.roPtr` relocation
(routes to `.data.rel.ro`). -/
def RodataDef.hasRelocs (d : RodataDef) : Bool :=
  d.items.any RodataItem.hasReloc

/-- Collect deterministic `RoReloc` records from `items` starting at byte offset `off`. -/
def RodataItem.listRelocs (off : Nat) : List RodataItem → List RoReloc
  | [] => []
  | it :: rest =>
    let here := match it with
      | .fnPtr sym => [{ offset := off, target := sym, addend := 0, isCode := true }]
      | .roPtr sym add => [{ offset := off, target := sym, addend := add, isCode := false }]
      | .bytes _ | .zero _ => []
    here ++ listRelocs (off + it.byteSize) rest

/-- Deterministic relocation list relative to byte offset `0` of `d`. -/
def RodataDef.relocs (d : RodataDef) : List RoReloc :=
  RodataItem.listRelocs 0 d.items

/-- Deterministic relocation list shifted by section base offset `baseOff`. -/
def RodataDef.relocsShifted (d : RodataDef) (baseOff : Nat) : List RoReloc :=
  RodataItem.listRelocs baseOff d.items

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

/-- Partial 64-bit code address assignment for function symbols (Harvard separation). -/
abbrev CodeAddrEnv : Type := Sym → Option (BitVec 64)

/-- Encode a 64-bit value into 8 little-endian bytes. -/
def u64ToLeBytes (v : BitVec 64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n &&& 0xFF)
  , UInt8.ofNat ((n >>> 8) &&& 0xFF)
  , UInt8.ofNat ((n >>> 16) &&& 0xFF)
  , UInt8.ofNat ((n >>> 24) &&& 0xFF)
  , UInt8.ofNat ((n >>> 32) &&& 0xFF)
  , UInt8.ofNat ((n >>> 40) &&& 0xFF)
  , UInt8.ofNat ((n >>> 48) &&& 0xFF)
  , UInt8.ofNat ((n >>> 56) &&& 0xFF) ]

/-- Materialize a `RodataItem` into little-endian bytes, resolving `.fnPtr` via `codeAddr` and
`.roPtr` via `roAddr`. Reduces to `some it.evalBytes` when `!it.hasReloc`. -/
def RodataItem.evalBytesAt (roAddr : RoEnv) (codeAddr : CodeAddrEnv) :
    RodataItem → Option (List UInt8)
  | .bytes d => some d.data.toList
  | .zero n => some (List.replicate n 0)
  | .fnPtr sym => (codeAddr sym).map u64ToLeBytes
  | .roPtr sym add => (roAddr sym).map fun p => u64ToLeBytes (p + add.toBitVec)

/-- Materialize a list of `RodataItem`s with resolved 64-bit pointer relocations. -/
def RodataItem.listEvalBytesAt (roAddr : RoEnv) (codeAddr : CodeAddrEnv) :
    List RodataItem → Option (List UInt8)
  | [] => some []
  | it :: rest => do
    let bs ← it.evalBytesAt roAddr codeAddr
    let rs ← listEvalBytesAt roAddr codeAddr rest
    pure (bs ++ rs)

/-- Materialize a `RodataDef` with resolved `.fnPtr`/`.roPtr` 64-bit pointer relocations. -/
def RodataDef.evalBytesAt (roAddr : RoEnv) (codeAddr : CodeAddrEnv) (d : RodataDef) :
    Option (List UInt8) :=
  RodataItem.listEvalBytesAt roAddr codeAddr d.items

/-- Immutable read-only data (and Harvard code-address) state shared across module execution. -/
structure RoState where
  addr : RoEnv
  mem : Mem 64
  codeAddr : CodeAddrEnv := fun _ => none

/-- Empty read-only state (no symbols, empty read-only memory, no code addresses). -/
def RoState.empty : RoState := { addr := fun _ => none, mem := ∅, codeAddr := fun _ => none }

/-- `ro₂` extends `ro₁` when every `.rodata` symbol binding and mapped byte of `ro₁` is preserved
in `ro₂`. -/
structure RoState.Extends (ro₁ ro₂ : RoState) : Prop where
  addr_mono : ∀ sym p, ro₁.addr sym = some p → ro₂.addr sym = some p
  mem_mono : ∀ (k : BitVec 64) (b : UInt8), ro₁.mem[k]? = some b → ro₂.mem[k]? = some b

/-- Harvard extension: `ro₂` extends `ro₁` on `.rodata` symbols, `.rodata` bytes, and `codeAddr`. -/
structure RoState.CodeExtends (ro₁ ro₂ : RoState) : Prop extends ro₁.Extends ro₂ where
  codeAddr_mono : ∀ sym p, ro₁.codeAddr sym = some p → ro₂.codeAddr sym = some p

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

/-- Separation-logic layout predicate for `.rodata`/`.data.rel.ro` definitions with resolved
64-bit `.fnPtr`/`.roPtr` relocations under `(roAddr, codeAddr)`. -/
def rodataMemAt (roAddr : RoEnv) (codeAddr : CodeAddrEnv) : List RodataDef → Mem 64 → Prop
  | [] => emp
  | d :: ds => fun m =>
      ∃ p bs, roAddr d.name = some p ∧ d.evalBytesAt roAddr codeAddr = some bs ∧
        0 < d.align ∧ d.align ∣ p.toNat ∧ p.toNat + d.byteSize < 2 ^ 64 ∧
        (Eq (bs.At p) ⋆ rodataMemAt roAddr codeAddr ds) m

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
          .ok ({ addr := addr', mem := mem' }, endCur)

/-- Pack a list of relocation-free `RodataDef`s with distinct names starting at `base` into an
`RoState`. Fails closed on relocatable `.fnPtr`/`.roPtr` entries (use `packRodataAt` instead). -/
def packRodata (base : BitVec 64) (ds : List RodataDef) : Except String RoState :=
  if !listNodup (ds.map RodataDef.name) then
    .error "packRodata: duplicate rodata symbol name"
  else if ds.any RodataDef.hasRelocs then
    .error "packRodata: relocatable rodata (.fnPtr/.roPtr) requires packRodataAt"
  else
    match packRodataAux base.toNat ds with
    | .error e => .error e
    | .ok (ro, _) => .ok ro

/-- Pass 1 of relocated packing: assign aligned addresses to every `RodataDef` in `ds`. -/
def packRodataAddrsAux (cur : Nat) : List RodataDef → Except String (RoEnv × Nat)
  | [] => .ok (fun _ => none, cur)
  | d :: ds =>
    if !d.alignOk then
      .error s!"packRodataAt: invalid alignment {d.align} for {d.name}"
    else
      let aligned := alignUp cur d.align
      let sz := d.byteSize
      if !(aligned + sz < 2 ^ 64) then
        .error s!"packRodataAt: address overflow for {d.name}"
      else
        let p := BitVec.ofNat 64 aligned
        match packRodataAddrsAux (aligned + sz) ds with
        | .error e => .error e
        | .ok (restAddr, endCur) =>
          .ok (fun s => if s == d.name then some p else restAddr s, endCur)

/-- Pass 2 of relocated packing: materialize relocated bytes under `(roAddr, codeAddr)`. -/
def packRodataMemAtAux (roAddr : RoEnv) (codeAddr : CodeAddrEnv) :
    List RodataDef → Except String (Mem 64)
  | [] => .ok ∅
  | d :: ds =>
    match roAddr d.name, d.evalBytesAt roAddr codeAddr with
    | some p, some bs =>
      match packRodataMemAtAux roAddr codeAddr ds with
      | .error e => .error e
      | .ok restMem => .ok ((bs.At p).union restMem)
    | none, _ => .error s!"packRodataAt: missing rodata address for {d.name}"
    | _, none => .error s!"packRodataAt: unresolved relocation in {d.name}"

/-- Pack `ds` starting at `base` into an `RoState` with all `.fnPtr`/`.roPtr` relocations
materialized under `codeAddr` and the assigned `.rodata` addresses. -/
def packRodataAt (base : BitVec 64) (codeAddr : CodeAddrEnv) (ds : List RodataDef) :
    Except String RoState :=
  if !listNodup (ds.map RodataDef.name) then
    .error "packRodataAt: duplicate rodata symbol name"
  else
    match packRodataAddrsAux base.toNat ds with
    | .error e => .error e
    | .ok (roAddr, _) =>
      match packRodataMemAtAux roAddr codeAddr ds with
      | .error e => .error e
      | .ok mem => .ok { addr := roAddr, mem, codeAddr }

/-- Metadata for one packed `.rodata` / `.data.rel.ro` symbol inside a contiguous byte image. -/
structure RodataEntry where
  name : Sym
  offset : Nat
  size : Nat
  align : Nat
  isGlobal : Bool := false
  relocs : List RoReloc := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Contiguous little-endian `.rodata` / `.data.rel.ro` byte image packed with per-symbol
alignment padding and shifted relocation records. -/
structure PackedRodata where
  bytes : ByteArray
  entries : List RodataEntry
  maxAlign : Nat
  relocs : List RoReloc := []
  deriving Inhabited

/-- Append `n` zero bytes to `buf`. -/
def appendZeroBytes (buf : ByteArray) (n : Nat) : ByteArray :=
  if n == 0 then buf else buf ++ ByteArray.mk (Array.replicate n 0)

/-- Linearly pack `ds` starting at byte offset `0` into a contiguous `PackedRodata` image. -/
def packRodataImageAux (maxAl : Nat) (buf : ByteArray) (acc : List RodataEntry) :
    List RodataDef → Except String PackedRodata
  | [] =>
    let ents := acc.reverse
    .ok { bytes := buf, entries := ents, maxAlign := maxAl,
          relocs := ents.flatMap RodataEntry.relocs }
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
          isGlobal := d.isGlobal, relocs := d.relocsShifted aligned }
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

/-- Pack a relocation-free list of `RodataDef`s into a contiguous `PackedRodata` byte image,
failing closed if any entry carries `.fnPtr` or `.roPtr` relocations. -/
def packRodataImageNoRelocs (ds : List RodataDef) : Except String PackedRodata :=
  if ds.any RodataDef.hasRelocs then
    .error "packRodataImageNoRelocs: relocatable rodata (.fnPtr/.roPtr) is not supported"
  else
    packRodataImage ds

end LeanQbe.T
