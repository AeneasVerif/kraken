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
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

namespace LeanQbe.T

open Std Std.ExtHashMap

@[expose] public section

/-- Relocation patch record derived deterministically from `RodataItem`s. -/
structure RoReloc where
  offset : Nat
  target : Sym
  addend : Int64 := 0
  isCode : Bool := true
  deriving Inhabited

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

/-- Byte length of a single `RodataItem` without materializing byte lists. -/
def RodataItem.byteSize (it : RodataItem) : Nat :=
  RodataItem.casesOn it (fun d => d.size) (fun n => n) (fun _ => 8) (fun _ _ => 8)

/-- Materialize a `RodataItem` into its little-endian placeholder byte list (8 zero bytes for
relocatable pointer items). -/
def RodataItem.evalBytes (it : RodataItem) : List UInt8 :=
  RodataItem.casesOn it (fun d => d.data.toList) (fun n => List.replicate n 0)
    (fun _ => List.replicate 8 0) (fun _ _ => List.replicate 8 0)

/-- True iff this item requires a 64-bit link/load-time pointer relocation. -/
def RodataItem.hasReloc (it : RodataItem) : Bool :=
  RodataItem.casesOn it (fun _ => false) (fun _ => false) (fun _ => true) (fun _ _ => true)

/-- Named, aligned, immutable read-only data symbol in a `Module`. -/
structure RodataDef where
  name : Sym
  align : Nat := 1
  items : List RodataItem
  isGlobal : Bool := false
  deriving Inhabited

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
    RodataItem.casesOn it
      (fun bs => acc ++ bs)
      (fun n => acc ++ ByteArray.mk (Array.replicate n 0))
      (fun _ => acc ++ ByteArray.mk (Array.replicate 8 0))
      (fun _ _ => acc ++ ByteArray.mk (Array.replicate 8 0))) ByteArray.empty

/-- True iff `d` contains at least one `.fnPtr` or `.roPtr` relocation
(routes to `.data.rel.ro`). -/
def RodataDef.hasRelocs (d : RodataDef) : Bool :=
  d.items.any RodataItem.hasReloc

/-- Collect deterministic `RoReloc` records from `items` starting at byte offset `off`. -/
def RodataItem.listRelocs (off : Nat) : List RodataItem → List RoReloc
  | [] => []
  | it :: rest =>
    let here : List RoReloc := RodataItem.casesOn it
      (fun _ => []) (fun _ => [])
      (fun sym => [{ offset := off, target := sym, addend := 0, isCode := true }])
      (fun sym add => [{ offset := off, target := sym, addend := add, isCode := false }])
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
def RodataItem.evalBytesAt (roAddr : RoEnv) (codeAddr : CodeAddrEnv) (it : RodataItem) :
    Option (List UInt8) :=
  RodataItem.casesOn it
    (fun d => some d.data.toList)
    (fun n => some (List.replicate n 0))
    (fun sym => (codeAddr sym).map u64ToLeBytes)
    (fun sym add => (roAddr sym).map fun p => u64ToLeBytes (p + add.toBitVec))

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

/-- Monotonicity of `.rodata` symbol bindings from `ro₁` to `ro₂`. -/
abbrev RoState.AddrMono (ro₁ ro₂ : RoState) : Prop :=
  ∀ sym p, ro₁.addr sym = some p → ro₂.addr sym = some p

/-- Monotonicity of `.rodata` mapped bytes from `ro₁` to `ro₂`. -/
abbrev RoState.MemMono (ro₁ ro₂ : RoState) : Prop :=
  ∀ (k : BitVec 64) (b : UInt8), ro₁.mem[k]? = some b → ro₂.mem[k]? = some b

/-- Monotonicity of Harvard code-address bindings from `ro₁` to `ro₂`. -/
abbrev RoState.CodeAddrMono (ro₁ ro₂ : RoState) : Prop :=
  ∀ sym p, ro₁.codeAddr sym = some p → ro₂.codeAddr sym = some p

/-- `ro₂` extends `ro₁` when every `.rodata` symbol binding and mapped byte of `ro₁` is preserved
in `ro₂`. -/
structure RoState.Extends (ro₁ ro₂ : RoState) : Prop where
  addr_mono : ro₁.AddrMono ro₂
  mem_mono : ro₁.MemMono ro₂

/-- Harvard extension: `ro₂` extends `ro₁` on `.rodata` symbols, `.rodata` bytes, and `codeAddr`. -/
structure RoState.CodeExtends (ro₁ ro₂ : RoState) : Prop extends ro₁.Extends ro₂ where
  codeAddr_mono : ro₁.CodeAddrMono ro₂

/-- SLRO read memory combining immutable `ro` and mutable `m`.
In `Std.ExtHashMap`, right operand `m` takes precedence on overlap; whenever `m.inter ro = ∅`,
`roLoadMem ro m = m.union ro`. -/
abbrev roLoadMem (ro m : Mem 64) : Mem 64 := ro.union m

/-- Single-entry separation-logic layout predicate for `.rodata` definitions. -/
abbrev rodataMemOne (addr : RoEnv) (d : RodataDef) (rest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ p, addr d.name = some p ∧ 0 < d.align ∧ d.align ∣ p.toNat ∧
    p.toNat + d.byteSize < 2 ^ 64 ∧ (Eq ((d.evalBytes).At p) ⋆ rest) m

/-- Separation-logic layout predicate for a list of `.rodata` definitions under `addr`. -/
def rodataMem (addr : RoEnv) : List RodataDef → Mem 64 → Prop
  | [] => emp
  | d :: ds => rodataMemOne addr d (rodataMem addr ds)

/-- Single-entry separation-logic layout predicate for relocated `.rodata`/`.data.rel.ro`. -/
abbrev rodataMemAtOne (roAddr : RoEnv) (codeAddr : CodeAddrEnv) (d : RodataDef)
    (rest : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ p bs, roAddr d.name = some p ∧ d.evalBytesAt roAddr codeAddr = some bs ∧
    0 < d.align ∧ d.align ∣ p.toNat ∧ p.toNat + d.byteSize < 2 ^ 64 ∧ (Eq (bs.At p) ⋆ rest) m

/-- Separation-logic layout predicate for `.rodata`/`.data.rel.ro` definitions with resolved
64-bit `.fnPtr`/`.roPtr` relocations under `(roAddr, codeAddr)`. -/
def rodataMemAt (roAddr : RoEnv) (codeAddr : CodeAddrEnv) : List RodataDef → Mem 64 → Prop
  | [] => emp
  | d :: ds => rodataMemAtOne roAddr codeAddr d (rodataMemAt roAddr codeAddr ds)

/-- Round `n` up to the next multiple of `align` (identity if `align = 0`). -/
def alignUp (n align : Nat) : Nat :=
  if align == 0 then n
  else
    let rem := n % align
    if rem == 0 then n else n + (align - rem)

/-- Error message for invalid alignment during `.rodata` packing. -/
def roErrAlign (tag : String) (d : RodataDef) : String :=
  s!"{tag}: invalid alignment {d.align} for {d.name}"

/-- Error message for 64-bit address overflow during `.rodata` packing. -/
def roErrOverflow (tag : String) (d : RodataDef) : String :=
  s!"{tag}: address overflow for {d.name}"

/-- Linearly pack a list of `RodataDef`s starting from byte cursor `cur` into an `RoState`. -/
def packRodataAux (cur : Nat) : List RodataDef → Except String (RoState × Nat)
  | [] => .ok (RoState.empty, cur)
  | d :: ds =>
    if !d.alignOk then .error (roErrAlign "packRodata" d)
    else
      let aligned := alignUp cur d.align
      let sz := d.byteSize
      if !(aligned + sz < 2 ^ 64) then .error (roErrOverflow "packRodata" d)
      else
        let p := BitVec.ofNat 64 aligned
        Except.casesOn (packRodataAux (aligned + sz) ds) .error fun r =>
          let addr' : RoEnv := fun s => if s == d.name then some p else r.1.addr s
          let mem' : Mem 64 := (d.evalBytes.At p).union r.1.mem
          .ok ({ addr := addr', mem := mem' }, r.2)

/-- Pack a list of relocation-free `RodataDef`s with distinct names starting at `base` into an
`RoState`. Fails closed on relocatable `.fnPtr`/`.roPtr` entries (use `packRodataAt` instead). -/
def packRodata (base : BitVec 64) (ds : List RodataDef) : Except String RoState :=
  if !listNodup (ds.map RodataDef.name) then
    .error "packRodata: duplicate rodata symbol name"
  else if ds.any RodataDef.hasRelocs then
    .error "packRodata: relocatable rodata (.fnPtr/.roPtr) requires packRodataAt"
  else
    Except.casesOn (packRodataAux base.toNat ds) .error fun r => .ok r.1

/-- Pass 1 of relocated packing: assign aligned addresses to every `RodataDef` in `ds`. -/
def packRodataAddrsAux (cur : Nat) : List RodataDef → Except String (RoEnv × Nat)
  | [] => .ok (fun _ => none, cur)
  | d :: ds =>
    if !d.alignOk then .error (roErrAlign "packRodataAt" d)
    else
      let aligned := alignUp cur d.align
      let sz := d.byteSize
      if !(aligned + sz < 2 ^ 64) then .error (roErrOverflow "packRodataAt" d)
      else
        let p := BitVec.ofNat 64 aligned
        Except.casesOn (packRodataAddrsAux (aligned + sz) ds) .error fun r =>
          .ok (fun s => if s == d.name then some p else r.1 s, r.2)

/-- Pass 2 of relocated packing: materialize relocated bytes under `(roAddr, codeAddr)`. -/
def packRodataMemAtAux (roAddr : RoEnv) (codeAddr : CodeAddrEnv) :
    List RodataDef → Except String (Mem 64)
  | [] => .ok ∅
  | d :: ds =>
    Option.casesOn (roAddr d.name)
      (.error s!"packRodataAt: missing rodata address for {d.name}") fun p =>
      Option.casesOn (d.evalBytesAt roAddr codeAddr)
        (.error s!"packRodataAt: unresolved relocation in {d.name}") fun bs =>
        Except.casesOn (packRodataMemAtAux roAddr codeAddr ds) .error fun restMem =>
          .ok ((bs.At p).union restMem)

/-- Pack `ds` starting at `base` into an `RoState` with all `.fnPtr`/`.roPtr` relocations
materialized under `codeAddr` and the assigned `.rodata` addresses. -/
def packRodataAt (base : BitVec 64) (codeAddr : CodeAddrEnv) (ds : List RodataDef) :
    Except String RoState :=
  if !listNodup (ds.map RodataDef.name) then
    .error "packRodataAt: duplicate rodata symbol name"
  else
    Except.casesOn (packRodataAddrsAux base.toNat ds) .error fun r =>
      Except.casesOn (packRodataMemAtAux r.1 codeAddr ds) .error fun mem =>
        .ok { addr := r.1, mem, codeAddr }

/-- Metadata for one packed `.rodata` / `.data.rel.ro` symbol inside a contiguous byte image. -/
structure RodataEntry where
  name : Sym
  offset : Nat
  size : Nat
  align : Nat
  isGlobal : Bool := false
  relocs : List RoReloc := []
  deriving Inhabited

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
    if !d.alignOk then .error (roErrAlign "packRodataImage" d)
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

end

/-! ## Non-exposed `BEq`, `DecidableEq`, and `Repr` instances -/

public section

deriving instance BEq, DecidableEq, Repr for RoReloc

/-- Structural boolean equality on `RodataItem`. -/
def RodataItem.beq (x y : RodataItem) : Bool :=
  RodataItem.casesOn x
    (fun a => RodataItem.casesOn y (fun b => a.data == b.data)
      (fun _ => false) (fun _ => false) (fun _ _ => false))
    (fun m => RodataItem.casesOn y (fun _ => false)
      (fun n => m == n) (fun _ => false) (fun _ _ => false))
    (fun s₁ => RodataItem.casesOn y (fun _ => false)
      (fun _ => false) (fun s₂ => s₁ == s₂) (fun _ _ => false))
    (fun s₁ a₁ => RodataItem.casesOn y (fun _ => false)
      (fun _ => false) (fun _ => false) (fun s₂ a₂ => s₁ == s₂ && a₁ == a₂))

instance : BEq RodataItem := ⟨RodataItem.beq⟩

deriving instance BEq for RodataDef
deriving instance Repr, BEq, DecidableEq for RodataEntry

end

end LeanQbe.T
